import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c1023M : Machine 4 := unpackMachine4 7938315217
noncomputable def c1023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0c3330c00f033433200c0c300304303
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1023t⟩
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  decide +kernel
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 7938331257
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3040fdc3f7c0cc007c3000c0c3030300c1
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c03f003f00ccc33ccbf32f0c8332ccc8003
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 7938331277
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70c103f70fd3033c0c00c0c30f0c00c1
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc03330fcc3fcc80030ccb3323ccb003
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 7938331297
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70c103f70fd3033c0c00c0c30f0c00c1
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc00ccc3f30ff320ccb3323cc8003
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 7938331337
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03f4332330cc0c00c0c3000300c1
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 7938331357
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03f4332330c0c100c0c30303003d
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 7938331397
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0cc8cc3003c0c100c0c3030300fd
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 7938331437
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330f00f33f7cfd0ccbc3c0307c3000c0c3030f00fd
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 7938331477
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70c103f70fd30f3c3c00c0c30f0c00c1
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc03330fcc3fcc80030ccb3323ccb003
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 7938331497
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70c103f70fd30f3c3c00c0c30f0c00c1
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc03330fcc3fcc80030ccb3323ccb003
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 7938331537
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f3c03f03f000c0c303cc0c3c
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33cfc303f4332330f00f
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 7938331557
noncomputable def c1034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c332330c0c100c0c3030f00fd
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1034t⟩
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  decide +kernel
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 7938331597
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3c0cf0cc8cc3c03cf3c030433000c0c3030f00fd
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 7947939217
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f40fdc3f40c1c307c3000c0c30f004c3d
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30f00fc00cc03330cc0ef038f320ccb332fcc8003
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 7967139217
noncomputable def c1037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03c3323038cc30304c3d00c0c30f0040fd
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1037t⟩
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  decide +kernel
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 7979939217
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f40fdc3f40c1c307c3000c0c30f004c3d
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30f00fc00fc03330cc3ef0f8f320ccb332fcc8003
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 7999139217
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40c1f307c0100c0c300cc3f01
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f00fcc3cf3e03f433230f8cc3
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 7941547217
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33043c10fc33f00304f3003c0c3000c3030ccc30f0
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3cfc3c03f30f0c38f0e03f43323038cc3
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 7944747217
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32c3f4cfdf3f40c1c307c3000c0c30c0040fd
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c03f003f00ccc3303bc0eccc8f32fcc8003
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 7947947217
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320ccb0fd33f7cfd03070c100c0c30f0c00fd
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc03330fcc3f0380033ccbf32303b003
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 7960747217
noncomputable def c1043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd30f7c3dc3f70c100f7c3000c0c30030703d
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c03fc03000f003330ff32303b332f0c83323ccbc0e
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1043t⟩
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tl.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 7967147217
noncomputable def c1044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3038cc3003c0fd00c0c300304332
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1044t⟩
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  decide +kernel
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 7973547217
noncomputable def c1045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330f00f0cc8c3ef0f80fd33f7c3000c0c300307cfd
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1045t⟩
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  decide +kernel
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 7976747217
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0cc8c3e330c0c100c0c30f0040fd
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 7979947217
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320ccb0fd33f7cfd03070c100c0c30f0c00fd
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc03330fcc3f0f80033ccbf3230fb003
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 7983147217
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0fd33f7cfd03070c100c0c30f0c00fd
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc03330fcc3f0f80033ccbf3230fb003
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 7999147217
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3c0cf3cf8cc3c03c0fd0cc833000c0c300304c3e
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 7938355237
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0cc8cc3c03c0c100c0c3000300fd
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 7938355257
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc8cfdf3f40fd03070c1c3f40013033c0c003003030c3c30c033001
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc03cc0f330cc03f00fcc3000cf32fcc833230cbc32cccb003
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 7938355277
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd03070c1c3f700c3033c3000c0c300033c0c
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcc3300ccc3c03ff32000f332c0c83323ccb003
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 7938355297
noncomputable def c1053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003330f00f03040fd00c0c300030332
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1053t⟩
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  decide +kernel
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 7938355337
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0cc8cc3c03c0c100c0c3000300fd
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 7938355357
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x108400004030000055667400000643820000a810e08000000320100000000600003800aab80000052a1300002950201
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9800a557732c0002cacee6000ab2b01dc052990c0038003713b590000100d96b000040301dc000143c003a950713
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3059090457603) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2950029400280018000), (unpackWindows 9 3 5 0x32d6732c03b8ee65ac8b21084200038000), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3059090457603) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 7938355377
noncomputable def c1056tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c130033c00c00304000c000c03030cc0c3000c
noncomputable def c1056tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33032300cbc0320c0c80032c03f4c0fdf03f70032
noncomputable def c1056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1056tll c1056tlr
noncomputable def c1056trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0030000f00033000cc332fc0c80332c0ccbc332
noncomputable def c1056trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03cc00f0c03c30c3cc00cf003fc00f30c3
noncomputable def c1056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c1056trl c1056trr
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1056t⟩
theorem c1056tll_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tll.values = true := by
  decide +kernel
theorem c1056tlr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlr.values = true := by
  decide +kernel
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1056tll c1056tlr (by decide +kernel) c1056tll_closed c1056tlr_closed
theorem c1056trl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trl.values = true := by
  decide +kernel
theorem c1056trr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trr.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c1056trl c1056trr (by decide +kernel) c1056trl_closed c1056trr_closed
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 7938355397
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003330f00f03040fd00c0c300030332
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 7938355437
noncomputable def c1058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0cc8cc3c03c0c100c0c3000f00fd
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1058t⟩
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  decide +kernel
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 7938355477
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd03070c1c3f703c30f3c3000c0c3000f3c3c
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcc3f00ccc3c03ff32000f332f0c83323ccb003
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 7938355497
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd03070c1c3f703c30f3c3000c0c3000f3c3c
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f330fcc3c03f003300ff32ccc8f32000fc03
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 7938355537
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c10f040f000c0c303cc003c
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cf0fc33cc0f330cfc3c03f30f
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 7938355557
noncomputable def c1062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0cc8cc3c03c0c100c0c3000f00fd
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1062t⟩
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  decide +kernel
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 7938355577
noncomputable def c1063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2330f00f03040fd00c0c3000f0332
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1063t⟩
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  decide +kernel
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 7938355597
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f303c0c3330c00f03040fd00c0c3000f0332
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 7938371217
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03ccc33f0f30f03f40c10f04f3000c0c300fc0332
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 7938379217
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f330cfc3cc3c3c103f4f3000c0c300304332
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 7938387237
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0c300c10f040f000c0c303cc03f0
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfc33cccfcf3f00f0fc8cc33f0f30f
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 7938387257
noncomputable def c1068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f2330f00f03040fd00c0c300c30332
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  decide +kernel
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 7938387277
noncomputable def c1069tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30030cc0c30c30c00033000c000c03030cc0c0c00c
noncomputable def c1069tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30332000cb003200ccb00fd0030700c1003f4c0fd
noncomputable def c1069tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c1069tll c1069tlr
noncomputable def c1069trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000c33f2ccfc8000300fcb03f2003cb00f2303c8c3f2
noncomputable def c1069trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cfcc03c30cfcc33cc00f0c00c30c3cc30c300f
noncomputable def c1069tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c1069trl c1069trr
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c1069t⟩
theorem c1069tll_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tll.values = true := by
  decide +kernel
theorem c1069tlr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tlr.values = true := by
  decide +kernel
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c1069tll c1069tlr (by decide +kernel) c1069tll_closed c1069tlr_closed
theorem c1069trl_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069trl.values = true := by
  decide +kernel
theorem c1069trr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069trr.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c1069trl c1069trr (by decide +kernel) c1069trl_closed c1069trr_closed
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 7938387297
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03cccf030ccc3003c0fd0cc830c00c0c3003043f2
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 7938387337
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330f333c3f2330f00f03040fd00c0c300c30332
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 7938387397
noncomputable def c1072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c30fcc3c00f030ccc3c03c0030cc83f2030403030c030c03f4303
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1072t⟩
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  decide +kernel
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 7938387437
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0cf00c103f4cf000c0c303cc0ff0
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfc33cccfcf3f00f0fc8cc33f0f30f
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 7938387477
noncomputable def c1074tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cf3f03c00cf3033c0c0f3303c000c03030cc0c0f03c
noncomputable def c1074tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc8f032fc0c80332003f700fdfccf000c1c0307c0fd
noncomputable def c1074tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c1074tll c1074tlr
noncomputable def c1074trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000cf3f2fcfc8000300fcb03f20c3cb30f2fc3cbc3f2
noncomputable def c1074trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cffc03c30cfcc33cc00ffc00c30c3cc30cf00f
noncomputable def c1074tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245763) c1074trl c1074trr
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1074t⟩
theorem c1074tll_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tll.values = true := by
  decide +kernel
theorem c1074tlr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tlr.values = true := by
  decide +kernel
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c1074tll c1074tlr (by decide +kernel) c1074tll_closed c1074tlr_closed
theorem c1074trl_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074trl.values = true := by
  decide +kernel
theorem c1074trr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074trr.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245763) c1074trl c1074trr (by decide +kernel) c1074trl_closed c1074trr_closed
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 7938387497
noncomputable def c1075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f2330f00f03040fd00c0c300cf0332
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1075t⟩
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  decide +kernel
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 7938387537
noncomputable def c1076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203043c103f40f000c0c303cc033c
noncomputable def c1076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccfcf3f30f330cfc3c03f0cf
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1076t⟩
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tl.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tr.values = true := by
  decide +kernel
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 7938387557
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330f333c3f2330f00f03040fd00c0c300cf0332
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 7938387577
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccfcc3cf0fc03c3f2330cc0f0cc80c103f403c00c0c300cf00f2
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 7938387597
noncomputable def c1079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc3cccfc03ccc3003c30f0fc80fd0cc833c00c0c3003040c3
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1079t⟩
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  decide +kernel
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 7938395217
noncomputable def c1080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330f033ccc30f0f00f03040fd00c0c300cc0332
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1080t⟩
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  decide +kernel
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 9227843217
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccb0320ccb33203070c100c0c01f004032
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc03330fcc3f038003003b00e303b003
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 9237443217
noncomputable def c1082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0038cc303040303004332
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1082t⟩
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  decide +kernel
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 9240643217
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4210000100c00049c438200000549c78003800a9310000000060000000032010000a9388040000064382
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b20002992d9060000a2b01d8054a0ec00380036136510000100e0ca000040301d8000143c003aa4e613
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2784212550659) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x152549c00280018000), (unpackWindows 9 3 5 0x41943b20c8300763288a21084200038000), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2784212550659) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 9247043217
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c003330c33200c0c01030400e
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 9253467217
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0cc803e330c0c100c0c3030040cd
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 9253491217
noncomputable def c1086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f30f0cc803e330cc01030433000c0c303cc00cd
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1086t⟩
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  decide +kernel
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 9253547217
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ff0f8cc300fbcfd0cc8c3e03f7c010307c3000c0c303004cfd
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 9253571217
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04f0103043f000c0c303cc0c01
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33cfc30cc803e330f00f
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 9253587217
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33200f433d03f4c0100c0c303cc00c1
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f30f3c3f00f0fc803e330cc0f
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 9259843217
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbc320ccb33203070c100c0c01f004c32
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc03330fcc3f0f800300fb03e30fb003
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 9269443217
noncomputable def c1091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03ccc33f0f30f0cc80c10f04c0100c00f03c0403e
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1091t⟩
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  decide +kernel
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 9272643217
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f00f8cc303040303004332
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 9275891217
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e330f00f003433200c0c0103040f2
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 9275971217
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20f0403d0cc8f0100c00f030040c1
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cf0fc33cc0f330cfc3c03f30f
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 9279043217
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2884000040300012848e08000015279e4210000100c003800a9310000000060000000032010000a9424840000064382
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3aa5064b0010054a0fc0760152a433b28002992c0038003613a328000100c0002a4f40301d8000143d9460000a2b
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1736240530435) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15254a000280018000), (unpackWindows 9 3 5 0x51943b28ca300763288a21084200038000), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1736240530435) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 14338251237
noncomputable def c1096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f03ffccb3323cc8cc3c3370c1033400c00c0c300304332
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1096t⟩
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  decide +kernel
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 14338251257
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cdc33403200040c100c0c3000330c1
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f300ccc3f30c003ccc8f32fccb003
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 14338251277
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203370cd00c80c100c0c3000330c1
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30f0033ccbf32000cc03
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 14338251357
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c3203370cd00cb001030400c00c0c3000070c1
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c0fcc03f00ccc3fcc80030ccb3323ccb003
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 14338251377
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd00c80c100c0c3000330c1
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f300ccc3f30c003ccc8f32fccb003
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 14338251477
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203370cd30c80c100c0c3000f30c1
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30f0033ccbf32000fc03
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 14338251557
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f03ffccb3323cc8cc3c3370c1033403c00c0c300304332
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 14338251577
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33433203370cd333703c0307c3000c0c3000f30c1
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccc3f30f03fc3c8cf23ccbf3203cbcf2
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 14338259217
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cdc33403203070c100c0c30000400d
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f300ccc3f30c003ccc8f32fccb003
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 14341467217
noncomputable def c1105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f03f0038f32fcc8cc30cc80cdc3340c100c0c30c307332
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1105t⟩
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  decide +kernel
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 14344667217
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0cd00cb03203070c100c0c3000040cd
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f300ccc3f30c0033ccbf32003b003
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 14347867217
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332c3340320ccb0c100c0c3003040cd
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30f003fcc800e000cc03
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 14351067217
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f330fcc30038f32fcc80030cc80cdc3340c100c0c30c307332
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 14357467217
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c1cf0c33330003040c30000c0c030cc0c0cc30
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3fc0c3830c3300ff0c0e333340332c0038030e
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 14360667217
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32c334032c0c80c1c30400100c0c30c0040cd
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c0fcc03f00ccc30038003ccc8f32fccb003
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 14363867217
noncomputable def c1111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c334032c0cb0c100c0c3003040cd
noncomputable def c1111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f300ccc3f30c0033ccbf32003b003
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1111t⟩
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tl.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tr.values = true := by
  decide +kernel
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 14367067217
noncomputable def c1112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc3f30c003fcc800ec00f332c334332c30403030c00c10334f32
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1112t⟩
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  decide +kernel
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 14373467217
noncomputable def c1113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f03f00f8f32fcc8cc30cc80cdc3340c100c0c30c307332
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1113t⟩
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  decide +kernel
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 14376667217
noncomputable def c1114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc3f30c03e3ccbf32c0f833203370cd030403030c0c01c307332
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1114t⟩
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  decide +kernel
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 14379867217
noncomputable def c1115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332c334c320ccb0c100c0c3003040cd
noncomputable def c1115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30f003fcc803e000fc03
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1115t⟩
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tl.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tr.values = true := by
  decide +kernel
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 14383067217
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0cd0ccb0c100c0c3003040cd
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30f003fcc803e000cc03
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 14392667217
noncomputable def c1117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f03f00f8f32fcc8cc30cc80cdc3340c100c0c30c307332
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1117t⟩
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  decide +kernel
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 14395867217
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f323337ccd0ccb0c10337c3000c0c3003070cd
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccc3f30f03ff3c803e03cb0f233cb03e
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 14399067217
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0cd0ccb0c100c0c3003040cd
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcc300ff0c3fcc803e030ccc3
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 14338275217
noncomputable def c1120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f330cf32fccbcc30cc80cdc3340c100c0c30c307332
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1120t⟩
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  decide +kernel
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 14338291217
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3073cf0ccfc33ff00ccc03f30000c3303000cc330f0
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc3cc3300fcc33f33f340332303340ccd30f3430c3
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 14341499217
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f010030733f0cffc0330103cc330f0000c3303000cc33cf0
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc3cc3300fcc33f00cc80c0e30334c3cd33f3430c3
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 14344699217
noncomputable def c1123tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf301fcc07c3010cc07330100c070301000c03030cc0c0c301
noncomputable def c1123tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c32cf0cb0c32330cbcc3230337c0cdc030400cdc03340c32
noncomputable def c1123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1123tll c1123tlr
noncomputable def c1123trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0ecf03b0c0e3303bcc0e30ccbc332ff0c80332c0cc80c0e
noncomputable def c1123trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003f300ffc0c30c30f30c33cc0ff303ff0383303ccc0cc0c3
noncomputable def c1123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c1123trl c1123trr
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1123t⟩
theorem c1123tll_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tll.values = true := by
  decide +kernel
theorem c1123tlr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tlr.values = true := by
  decide +kernel
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1123tll c1123tlr (by decide +kernel) c1123tll_closed c1123tlr_closed
theorem c1123trl_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123trl.values = true := by
  decide +kernel
theorem c1123trr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123trr.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c1123trl c1123trr (by decide +kernel) c1123trl_closed c1123trr_closed
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 14347899217
noncomputable def c1124t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f00cc80c0e0c30c00c1000c330300cc04c0cd
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1124t⟩
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124t.values = true := by
  decide +kernel
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 14351099217
noncomputable def c1125tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1c0304f3010cc073301fcc07030130c073030000c0303000c07c301
noncomputable def c1125tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x332c0cc8fc320f0cb3c32ff0cb0c32330cbc0cdc0334c0cd030cbcc32
noncomputable def c1125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1125tll c1125tlr
noncomputable def c1125trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc303f0c0c03033f03bfc0ec0c0fcc0e0f03b0c0ef0cc80c0e3303b3c0e
noncomputable def c1125trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00fcc03f0c30f30c3000ff00c33030ff303ccc0cf3030030fc0c3
noncomputable def c1125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13059) c1125trl c1125trr
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1125t⟩
theorem c1125tll_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tll.values = true := by
  decide +kernel
theorem c1125tlr_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tlr.values = true := by
  decide +kernel
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1125tll c1125tlr (by decide +kernel) c1125tll_closed c1125tlr_closed
theorem c1125trl_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125trl.values = true := by
  decide +kernel
theorem c1125trr_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125trr.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13059) c1125trl c1125trr (by decide +kernel) c1125trl_closed c1125trr_closed
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 14357499217
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0400c1ccfc33ff00cc073f30cc3c33c30000c33030cccc33cf0
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33f33cfc3cc3300fccc3f00cc80c0e33334c3cd33f3430c3
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 14360699217
noncomputable def c1127tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3aa03b4aaa800049c438200003b49c7ab550076931541401da4c6155007693100000190e0aaa60003b2501d4000ec960a60003b250000000c80400000001803a9200006014c48000180000169388040038076929
noncomputable def c1127tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b55000365b5414000d96e155000365b856a01d952cea8007654b542a01d952eb5a807654b000f693944eaa6000048f000e000d44c075000048f856a3b4aaaab5a8ed2aaa8298000123c0750ed283b
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1445943126698) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x761da569380018000), (unpackWindows 12 3 5 0xad6b0ad550a9d50aa990532b5542aa541403a80038000), c1127t⟩
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tl.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tr.values = true := by
  decide +kernel
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1445943126698) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 14363899217
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x780ed2aaa00016938e080000ed271ead5401da4c4f050076931855401da4c40000064382aa98000ec940750003b258298000ec954c4800018000000000600ea480001800000000c8040038076929
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8554000d96eb55000365bad6a01d952cf0a807654b856a01d952cf05000365b000e3b4a0eeaa6000048f000e000d44c075000048f856a3b4aaaab5a8ed2aaa8298000123c078007654b
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033626266282) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xec3b480018000), (unpackWindows 12 3 5 0xad6b0ad4f0a80f0aa990532b5542aa3c1403a80038000), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033626266282) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 14367099217
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x112b8f14bb200003c520780890f14bb2bdd801e28e51260078a3995d801e28e40000064382bb1c000f0b40760003c2d931c000f0b58e5800018000000000600ec580001800000000c8040038078a31
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x95d8000dd8ef760003763bdee01e194d12b807865395ee01e194d126000376300103c5250eec7000058f000e000d84c076000058fbdee3c52ec80006290403931c000163c0890078653
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2575788231602) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf03c500018000), (unpackWindows 13 3 5 0x5ef795ee895c0895d8e931d7bb2576224c01d800200038000), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2575788231602) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 14376699217
noncomputable def c1130t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f00cc80c3e0c30c00c1000c330300cc04c0cd
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1130t⟩
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130t.values = true := by
  decide +kernel
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 14379899217
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc8c0cdf033403323cc07f301000c330300cc0400c1
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fcf0c3fc30cc03f3f0fbfc3efccc80c3e0f0f830c3
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 14383099217
noncomputable def c1132tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf301fcc07c3010cc07330100c070301000c03030cc0c0c301
noncomputable def c1132tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c32cf0cb0c32330cbcc3230337c0cdc030400cdc03340c32
noncomputable def c1132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1132tll c1132tlr
noncomputable def c1132trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3ecf0fb0c3e330fbcc3e30ccbc332ff0c80332c0cc80c3e
noncomputable def c1132trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003f300ffc0c30c30f30c33cc0ff303ff0f83303ccc0cc0c3
noncomputable def c1132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c1132trl c1132trr
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1132t⟩
theorem c1132tll_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tll.values = true := by
  decide +kernel
theorem c1132tlr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tlr.values = true := by
  decide +kernel
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1132tll c1132tlr (by decide +kernel) c1132tll_closed c1132tlr_closed
theorem c1132trl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132trl.values = true := by
  decide +kernel
theorem c1132trr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132trr.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c1132trl c1132trr (by decide +kernel) c1132trl_closed c1132trr_closed
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 14392699217
noncomputable def c1133tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0400c1ccfc33ff00cc073f30cc3c33c30000c33030cccc33cf0
noncomputable def c1133tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33f33cfc3cc3300fccc3f00cc80c3e33334c3cd33f3430c3
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1133t⟩
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133tl.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133tr.values = true := by
  decide +kernel
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 14338307217
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c0fff32ccc8f32330c0cdc3340c100c0c30c304332
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 14338315217
noncomputable def c1135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c3040cd00c0c3003070cd
noncomputable def c1135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f330fcc300fc0c3cc0cf03fc0f0c3
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1135t⟩
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  decide +kernel
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 14338331277
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203f70fdc0c80c100c0c3030330c1
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30f0033ccbf32000cc03
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 14338331337
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c3300fcc0fd0030400fd00cc8c00c0c0333030000c0303000033300c
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 14338331477
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203f70fdf0c80c100c0c3030f30c1
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30f0033ccbf32000fc03
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 14338331537
noncomputable def c1139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff03ffcccff0c3fc0cff00ffc303f03ff0cc0f033f0000c3303003fc330fc
noncomputable def c1139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc03f0cf0c3fc3303fc033203cc8c0fd003040fc103ff430c3
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1139t⟩
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tl.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tr.values = true := by
  decide +kernel
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 14344739217
noncomputable def c1140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c8c3d03f70fdf0040c100c0c30c0070c1
noncomputable def c1140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c0ff003f00ccc3303bc0eccc8f32fcc8003
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1140t⟩
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  decide +kernel
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 14347939217
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80fdc3f703203070c100c0c30f004c3d
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc03330fcc3f0380033ccbf32303b003
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 14351139217
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33230f40fdc3f40c100c0c30f0070c1
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc00ccc3f30fc0e3ccbf323038003
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 14360739217
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cb0fd00cbc3dc0f4c3d03f70c1f0040c1c00403030c0001300403d
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc3f30cc03000f003f00cc0e003b00e3ccbc320ccb332fccbc0e
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 14363939217
noncomputable def c1144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c320ccb032c3f403230cb0c130f7c0100c0c3003040fd
noncomputable def c1144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c0ffc03c00cc03330cc0ef03800e3ccbf32c038003
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1144t⟩
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  decide +kernel
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 14367139217
noncomputable def c1145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f40fdc3f40c1c307c3000c0c30f004c3d
noncomputable def c1145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffcc300ff03f303bc0eccc8f32fcc8cc3
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1145t⟩
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tl.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tr.values = true := by
  decide +kernel
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 14373539217
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4c3df0f40fdf0040c100c0c30f0c30c1
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffc3e330fcc33ccbf32f3f4332ccc8c3e
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 14376739217
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f4c3d03f40c100c0c30f0070c1
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30cc3eccc8f32fccbc3e
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 14379939217
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80fdc3f7c3203070c100c0c30f004c3d
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffc03330fcc3f0f80033ccbf3230fb003
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 14383139217
noncomputable def c1149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc80fdc3f433203070c100c0c30f004c3d
noncomputable def c1149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff00ccc3f30c003fcc8c3ef0fb003
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1149t⟩
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tl.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tr.values = true := by
  decide +kernel
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 14392739217
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3d03f70fd03070c100c0c30f004c3d
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff0f8cc3f30ff320ccb3323cc8c3e
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 14344747217
noncomputable def c1151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0fd30cbc3203070c100c0c30c0040fd
noncomputable def c1151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff00ccc3f30c0033ccbf32303b003
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1151t⟩
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tl.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tr.values = true := by
  decide +kernel
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 14347947217
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332c3f70320ccb0c100c0c3003040fd
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30f003fcc8c0e000cc03
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 14351147217
noncomputable def c1153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc3f30c003fcc8c0ec00f332c3f4332c30403030c00c103f4f32
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1153t⟩
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  decide +kernel
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 14360747217
noncomputable def c1154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80fdc3f4c32c30403d00c0c30030703d
noncomputable def c1154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff00ccc3f30c0033ccbf32303b003
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1154t⟩
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  decide +kernel
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 14363947217
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332c0c8c32f0c80fdc3f40c100c0c30c304032
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c0fcc03f00ccc33038003fcc800ec03b003
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 14367147217
noncomputable def c1156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff30c03f3038f32fcc8cc30cc80fdc3f40c100c0c30c307332
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1156t⟩
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  decide +kernel
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 14373547217
noncomputable def c1157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f40c100c0c30f0c30c1
noncomputable def c1157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30cc3eccc8f32fccbc3e
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1157t⟩
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tl.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tr.values = true := by
  decide +kernel
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 14376747217
noncomputable def c1158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc3f30cc3e3ccbf32f0f833203f70fd030403030c3c01c307332
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1158t⟩
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  decide +kernel
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 14379947217
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332c3f7c320ccb0c100c0c3003040fd
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30f003fcc8c3e000fc03
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 14383147217
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0fd0ccb0c100c0c3003040fd
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30f003fcc8c3e000fc03
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 14392747217
noncomputable def c1161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f03f30f8f32fcc8cc30cc80fdc3f40c100c0c30c307332
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1161t⟩
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  decide +kernel
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 14338355217
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f40c100c0c30f0c30c1
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30fccc3ccc8f32fccbcc3
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 14338371257
noncomputable def c1163tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32010001598c804ee5b6e96c03b963bd6130ee5b6f584c000e01deae0003a5b7ab800000000600ee5800018000017acc600ee58ee96c0
noncomputable def c1163tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003713000f598dc4c0004c6438201dc000163c0775eb358f72e001dd355cb825b74d50000dbd66740770003bad01dd74b6eb40000064382
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15686045) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x96dc03bb6f51deb7acee96b6e91dd3598c0018000), (unpackWindows 4 3 5 0x1dc772c0038000), c1163t⟩
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tl.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tr.values = true := by
  decide +kernel
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15686045) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 14338371297
noncomputable def c1164tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xec4d5755b8000f55d66c0ec480755b84b9201d56e0000567118000000000600ec480001804b92000060000380759b0
noncomputable def c1164tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eb389d0000000c8040004e2320100003ace2752e48eab7543b123acdd10ec4aeb37444b92000dd512e4aeab754
noncomputable def c1164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298377692600) c1164tll c1164tlr
noncomputable def c1164trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6438201d8baaea958972eabaa5725cbaaea958970eabaa5625c000ea95c970003aa501d83aaea95c970eabaa5
noncomputable def c1164trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x189755754cf725c01d52bdc9755754af625c01d533c003800361301d8000123dc97000048f01d959c523c003ce23613
noncomputable def c1164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71713666) c1164trl c1164trr
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31675398821) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2aba80755d663aceb38aeab1d57388c0018000), (unpackWindows 7 3 5 0xe4b989700ec4b9276240038000), c1164t⟩
theorem c1164tll_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tll.values = true := by
  decide +kernel
theorem c1164tlr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tlr.values = true := by
  decide +kernel
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298377692600) c1164tll c1164tlr (by decide +kernel) c1164tll_closed c1164tlr_closed
theorem c1164trl_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164trl.values = true := by
  decide +kernel
theorem c1164trr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164trr.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71713666) c1164trl c1164trr (by decide +kernel) c1164trl_closed c1164trr_closed
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31675398821) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 14338371337
noncomputable def c1165tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc333f0cc3c33cf000fc33c30cccc33030000c030300f0c33f30
noncomputable def c1165tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f0ccc330c30cccc30cf0ccc030cc0c0ffc33ff0300333c0c
noncomputable def c1165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c1165tll c1165tlr
noncomputable def c1165trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc80f3230ff40ffd33ff400fd303f400c1ccf333fcc03f04ccfd
noncomputable def c1165trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffccf3f303fcccff300fccc3f0f30c33c30ff0cc33f
noncomputable def c1165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c1165trl c1165trr
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1165t⟩
theorem c1165tll_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tll.values = true := by
  decide +kernel
theorem c1165tlr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tlr.values = true := by
  decide +kernel
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c1165tll c1165tlr (by decide +kernel) c1165tll_closed c1165tlr_closed
theorem c1165trl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165trl.values = true := by
  decide +kernel
theorem c1165trr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165trr.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c1165trl c1165trr (by decide +kernel) c1165trl_closed c1165trr_closed
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
