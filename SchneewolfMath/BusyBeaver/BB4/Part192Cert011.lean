import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part192
noncomputable def c1031M : Machine 4 := unpackMachine4 14977503437
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d3037c0d03c7ffc00c400dfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f0f0bfcd030bccdfc34ccd3f34333
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 14977575437
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf3f3f43c20cccff3
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 14977583437
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c43f133f7cfc00c3c30f0f3ffc
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcfc3ff3fc3333ff7ffd0f08cf3
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 14980647457
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f0800ce00f0800f1c03c703c2cc0c7f03c0c0c7003c000c0003cf00f3f031
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3ff33f3ffccc33f3fcfcf0f33f3ccff0cef0338f0ce03cccff33
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 14987047457
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3fc0f330cfccf033f00cf3033fc0ccf0ce00f0bc00e003c40030fc0f3f031c000bf0ce
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 14996647457
noncomputable def c1036tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4ce6cac4026202b2ef0098ce6cbbc001259b2b11317ce6c58c000000006000004e6c1804c5e00016300004e6caa4
noncomputable def c1036tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c6e59ce6c400a96739b1026a59ce6c409a80b39b10000000ca040004d832814c6e00166c62f596739b1
noncomputable def c1036tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2402363114113) c1036tll c1036tlr
noncomputable def c1036trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1259cd959317800562e4c5f39cd8b80000065302002b39ce6c409ace739b14c6f39ce6c40003065302
noncomputable def c1036trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x12c19626c098cd837970012019626c0000ca6483001339cd95809880b365e026339cd9780988003797
noncomputable def c1036tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82261590) c1036trl c1036trr
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2402445375921) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x27399673016739b18328065000b360c0018000), (unpackWindows 4 3 5 0x26298bc0048000), c1036t⟩
theorem c1036tll_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tll.values = true := by
  decide +kernel
theorem c1036tlr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tlr.values = true := by
  decide +kernel
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2402363114113) c1036tll c1036tlr (by decide +kernel) c1036tll_closed c1036tlr_closed
theorem c1036trl_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036trl.values = true := by
  decide +kernel
theorem c1036trr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036trr.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82261590) c1036trl c1036trr (by decide +kernel) c1036trl_closed c1036trr_closed
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2402445375921) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 15012647457
noncomputable def c1037t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fff0fe03ccc33f3003c403c2000c3f03cfc0c4f0fe
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1037t⟩
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037t.values = true := by
  decide +kernel
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 14977455477
noncomputable def c1038tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1c00f3c03cfc0f3f030000c03030cc0c0003c
noncomputable def c1038tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0083002cc008f0cd0033700cdf0337f0cd
noncomputable def c1038tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1038tll c1038tlr
noncomputable def c1038trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccff33ffccf0f33c0f0bc3c203ccfcf33
noncomputable def c1038trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fff03f3c3ffc03ffcfcc003fc00fcf03f
noncomputable def c1038tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c1038trl c1038trr
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1038t⟩
theorem c1038tll_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tll.values = true := by
  decide +kernel
theorem c1038tlr_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tlr.values = true := by
  decide +kernel
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1038tll c1038tlr (by decide +kernel) c1038tll_closed c1038tlr_closed
theorem c1038trl_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038trl.values = true := by
  decide +kernel
theorem c1038trr_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038trr.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c1038trl c1038trr (by decide +kernel) c1038trl_closed c1038trr_closed
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 14977463477
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f002f0034f0cdfc3370031000c3f030fc0f000f1
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff0cfccf03ffc0fc0f3300f08f333fcccff0f3
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 14977479477
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303c2fc00803c23c33700cdf0337f0cdc03c7f03c003c73030000c03030fc0c000cd
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fffc0fcf0fff00fc003fc00fcf03fccfcfff330cfcfcf3303ccf0f333fccff3f3
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 14977495477
noncomputable def c1041tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x25a09ce702af682739c0026b39eb2f135680139c0001a09ce702af68000998000139eae91357800058c000000006000004e7a1804d5f39e963009a827acbc
noncomputable def c1041tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4e73d35001339cf4d40004f432814d5e004f4d409a8273d354d5b39ce700004ce7abd4001b39ce700096ce739c0abdb39ce7000000003281
noncomputable def c1041tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328892295616) c1041tll c1041tlr
noncomputable def c1041trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2f39ce1a809bce7386a026e09ce1a935c827386aabd739ce1a935c801386aabd609ce1a80000065302026b39cf4d6af580003020001a194c0800b827386a
noncomputable def c1041trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9a82706e7026b39c1b9d357ce706af000139c1b7c004ce706df00120196a6c004e865a9b0000329920c09a8003797026b3d0de5d35780066af
noncomputable def c1041tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1330582599786) c1041trl c1041trr
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329240423733) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4e7a9ce609cc009e86500cb3d0c0018000), (unpackWindows 4 3 5 0x26a9abc0048000), c1041t⟩
theorem c1041tll_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tll.values = true := by
  decide +kernel
theorem c1041tlr_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tlr.values = true := by
  decide +kernel
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328892295616) c1041tll c1041tlr (by decide +kernel) c1041tll_closed c1041tlr_closed
theorem c1041trl_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041trl.values = true := by
  decide +kernel
theorem c1041trr_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041trr.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1330582599786) c1041trl c1041trr (by decide +kernel) c1041trl_closed c1041trr_closed
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329240423733) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 14977503477
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x26b8b470f409a8278c3d00011c5ac940006316b254d5e004f0d5357e3168d80000000ca06af6800099800000000601357800058c4d5f1c5a36000062d6281
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4dac5a9b4d5e0019abc09a8003797026b8b59e5c0048065a9b00016b14c080000ca648300133c62d56af5800030200000194c0800058a6483
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302563669) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9e3009e2d1c63168e2d8b58009e2d1b58a01940018000), (unpackWindows 4 3 5 0x26a9abc0048000), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302563669) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 14977535477
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03f3c3fc33f300f080f333c0fcf0fdfc3f7f03c000c3f030003c7f002
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 14977559477
noncomputable def c1044t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03f3c3fc33f300f080f333c0fcf0fdfc3f7f03c000c3f030003c7f002
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1044t⟩
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044t.values = true := by
  decide +kernel
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 14977447497
noncomputable def c1045t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fc0f330cfcc03c2000c3f03c003c7f033
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1045t⟩
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045t.values = true := by
  decide +kernel
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 14977447537
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffc3fff0f3fcfcff00ffc3c3f3f0fc000c00ff0fc0f033fc
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc3ff33c3fcf3ff03f080f33003c40ff100f0833f3
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 14977495557
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c7f3c0cf0f3cf3f3cf0ffc033000c3c30fcc3c3c
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3fcfc3ffcfc3c20cccfcd3337ccdff34cf3
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 14977503557
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d3037c0d03c7ffc00c400dfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f0f0bfcd030bccdfc34ccd3f34333
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 14977575557
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4ffcfff00f1f0f3cfc00c3c300fc03fc
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcff3f0ffcff0f083330ff4ffdfff4cf3
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 14977583557
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c43f133f7cfc00c3c30f0f3ffc
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcfc3ff3fc3333ff7ffd0f08cf3
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 14987047577
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0ff03ccc33f33c0cfc033cc0cff0333c33803c2f003800f1000c3f03cc000bf0ce
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 14996647577
noncomputable def c1052t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcff0cfccf0ff3f338f0ce033380f33033c7f33c003c7f03c000c003300ccf003c2
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c1052t⟩
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052t.values = true := by
  decide +kernel
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 15012647577
noncomputable def c1053t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fc0f330cfcc03c2000c3f03c003c4f0fe
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1053t⟩
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053t.values = true := by
  decide +kernel
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 15028647577
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff100f083ffcffff000f1fc3f033fc000c00ff0fc0f3f3fc
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc3ff33c3fcf3ff3fff80f333c3f8f3fe03ff833f3
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 15035047577
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff803c203f08f0fefcff3fffc000c3f03cfc3f000f1
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff0ffccf0ff3cffc0f3303ff83ffe3fff833f3
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 15038247577
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3f833fe003c4fffcffff003c2fcff033fc3cff0f0fc000c3f03cfc3f03ffc
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff3fffcf3ff3c3fc33ff03ffc33f303fccfffe03ff83ffe03ccc3ff3
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 14977447597
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xf0ff03ccc33f3003c40030fc0f003c2
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 16267055217
noncomputable def c1058tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c2fc3c7f00d0000b00f1000c3c030003c4f0f1
noncomputable def c1058tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ce0cf3b33ce3cf38c0ce30f0bc3c2c003bc0ce
noncomputable def c1058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c1058tll c1058tlr
noncomputable def c1058trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33c3ccccf33f3ccff033c00cc30333c0cc0f33
noncomputable def c1058trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fff3f33c3ff33f33fccfff330cfccf3f3
noncomputable def c1058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c1058trl c1058trr
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1058t⟩
theorem c1058tll_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tll.values = true := by
  decide +kernel
theorem c1058tlr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tlr.values = true := by
  decide +kernel
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c1058tll c1058tlr (by decide +kernel) c1058tll_closed c1058tlr_closed
theorem c1058trl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trl.values = true := by
  decide +kernel
theorem c1058trr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trr.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c1058trl c1058trr (by decide +kernel) c1058trl_closed c1058trr_closed
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 16270255217
noncomputable def c1059tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03730f13c3c7f0f1003c700f1000c0c030f00c030f1
noncomputable def c1059tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3b03ce30f3bc3ce30f0bc3c2fc03403c2c0f0803ce
noncomputable def c1059tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1059tll c1059tlr
noncomputable def c1059trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc3f33cfcccff33c3ccccf333cf3bf3ce03ccfcf33
noncomputable def c1059trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff303ffc0ff3c3fc00ffccfccf3f3fcfcf00ff
noncomputable def c1059tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c1059trl c1059trr
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1059t⟩
theorem c1059tll_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tll.values = true := by
  decide +kernel
theorem c1059tlr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tlr.values = true := by
  decide +kernel
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1059tll c1059tlr (by decide +kernel) c1059tll_closed c1059tlr_closed
theorem c1059trl_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059trl.values = true := by
  decide +kernel
theorem c1059trr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059trr.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c1059trl c1059trr (by decide +kernel) c1059trl_closed c1059trr_closed
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 16279855217
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4beb37d94c5af9beb84004bebab454c5a000dea40048dfab45001237cdf640000003281000137e0a0409b006f9e8000000006022d50000180026d37d67a1316800050d
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12019626c004bf0589b0001829920c0988003697026337e1a5c098806fd36026337d74d80003e6fc2600000194c080003f05302000159bf0980000ca6483
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311800490721) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x137e26fabeb31be759bdf37806f7e0a01940018000), (unpackWindows 4 3 5 0x26298b40048000), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311800490721) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 16283055217
noncomputable def c1061tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xfb52898098806fb3600016a50c08000006530200014a50c080005294a264c5a000dea5316800050d9cda00014366d50000180000000006022d500001800000000ca0673680037a9
noncomputable def c1061tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x262fb52939319bed4a4e8ce76a52938098da94a4e4c676a5293a739da94a4e8ce74a52938098d294a4e4c674a52938004da94a469ce601becd8004d294a46001237da91a739d294a4e
noncomputable def c1061tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420617182006) c1061tll c1061tlr
noncomputable def c1061trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c674a5274e339d2949d39ce6000dafc004d29489b00136a5226c098d2949d30262000da5c0000ca648300014a1920e3398df6a4e9ce6fb529393198df6a4e9ce637da938004806589b
noncomputable def c1061trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2339806f9db9ce601be76e3398df69d39ce6fb5274d3198df69d39ce637da74c098bed49d34c66fb5274e339da949d302636a5274d319da949d39ce76a5274e339bed49d3
noncomputable def c1061tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695581223379) c1061trl c1061trr
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420682607182) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1becfb52d4a529400de01940018000), (unpackWindows 8 3 5 0x9ce719cd31981319cda98b40048000), c1061t⟩
theorem c1061tll_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tll.values = true := by
  decide +kernel
theorem c1061tlr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tlr.values = true := by
  decide +kernel
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420617182006) c1061tll c1061tlr (by decide +kernel) c1061tll_closed c1061tlr_closed
theorem c1061trl_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061trl.values = true := by
  decide +kernel
theorem c1061trr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061trr.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695581223379) c1061trl c1061trr (by decide +kernel) c1061trl_closed c1061trr_closed
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420682607182) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 16299055217
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fbf00dfc00803c2003c4f0f1000c3c030fc0c7f0f1
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff0cfccf03ffc0fff3fefc3f833fe3cff80f33
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 16302255217
noncomputable def c1063t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff03cccf3fefcff833f300f0bf0f1fc03400f1000c3c0303c3c433fe
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1063t⟩
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063t.values = true := by
  decide +kernel
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 16257471217
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fff03303ccc33f3f000803c2000c000f1fc034f033
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 16257479217
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f33c3fcf033fc0cc0f3300f0bc033000c000f1fc0373033
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 16257495277
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0ff3c0cff03303ccff00df000bf00c000c0f00c003c403c2
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 16257495297
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f33c3fff033cc0ccf03303ccff00d00f0bf00c000c0f00c003c7c033
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 16257495337
noncomputable def c1068t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fc03c203ccc33f33c03000f1000c0000c0c033f00d
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1068t⟩
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068t.values = true := by
  decide +kernel
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 16257495437
noncomputable def c1069tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f0fcfc0fcf0ff3c033f0ffcc0f0f0000c3f03003cc3f0f0
noncomputable def c1069tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c40f3c0fcf0ff3c3f0f0333c3ffc3fff03c0f0f33c
noncomputable def c1069tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1069tll c1069tlr
noncomputable def c1069trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3433cd3cf37f3cdfc334fccdfc037ff0d3c337fccd
noncomputable def c1069trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf0ff3f3fcf3ff03ccc33f33ff37ffcd00f083ff3
noncomputable def c1069tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1069trl c1069trr
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1069t⟩
theorem c1069tll_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tll.values = true := by
  decide +kernel
theorem c1069tlr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tlr.values = true := by
  decide +kernel
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1069tll c1069tlr (by decide +kernel) c1069tll_closed c1069tlr_closed
theorem c1069trl_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069trl.values = true := by
  decide +kernel
theorem c1069trr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069trr.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1069trl c1069trr (by decide +kernel) c1069trl_closed c1069trr_closed
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 16257495497
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fff03303ccc33f3003c7f00d000c0f03cfc0f003c2
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 16257495537
noncomputable def c1071tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff037f30d03fc403fc003c7f00d0c3f0f33c3fcf0f03c000c00ff03f0f03cfc
noncomputable def c1071tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ff3fffcf0ff0cfcc3ff33f3fc03c203f0bf3cdfc337fccdfff340f33
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261901) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1071t⟩
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tl.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tr.values = true := by
  decide +kernel
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261901) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 16257495557
noncomputable def c1072t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcff0cfccf0ff00f0bf30d0c3340f33fc03400f1033c4fc3c000c0f03c00cf3fc0d
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1072t⟩
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072t.values = true := by
  decide +kernel
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 16292711217
noncomputable def c1073tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff0003c7f3f00ffc0fff0fc3c033f0000c3f0303c3c0f3f0
noncomputable def c1073tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c083fcd3ff37ffcd3cf37f3cd3c337f0cd0cf340fcd
noncomputable def c1073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c1073tll c1073tlr
noncomputable def c1073trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3303ccc3f3e3fcfbff3e3ccfbf33e3c0fbf03e0ccf80f3e
noncomputable def c1073trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffcf3fffcffcffff3ffccf0ff0cfccf3f30ffcff0ff
noncomputable def c1073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c1073trl c1073trr
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1073t⟩
theorem c1073tll_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tll.values = true := by
  decide +kernel
theorem c1073tlr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tlr.values = true := by
  decide +kernel
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c1073tll c1073tlr (by decide +kernel) c1073tll_closed c1073tlr_closed
theorem c1073trl_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073trl.values = true := by
  decide +kernel
theorem c1073trr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073trr.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c1073trl c1073trr (by decide +kernel) c1073trl_closed c1073trr_closed
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 16257535277
noncomputable def c1074t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfccf0fffc0cc03c23c0cc0f33fc3f7f03d3c3f7f00c000c3f030003c7c002
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1074t⟩
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074t.values = true := by
  decide +kernel
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 16257535297
noncomputable def c1075t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0ff03ccc33f33c0cfc033cc0cff033fc3f7f03d3c3f7f00c000c3f030003c403c2
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1075t⟩
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075t.values = true := by
  decide +kernel
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 16257535337
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfccf0ff00f08f0fdfc3f40f33003c4f00cfc030000c000c3f0300c033f03d
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 16257535357
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0fffc3f403c203cccf03dfc0f7f00c000c3f030003c4f0fd
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 16257535437
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f33c3fff0fd00f080f33003c7f03d000c3f030fc0f0f0fd
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 16257535497
noncomputable def c1079t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0ff00f0bf03303ccff03d3c3f7f03c000c3f030003c7f0fd
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1079t⟩
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079t.values = true := by
  decide +kernel
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 16257535537
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff000f10fff3f3fc03ff0fffc0cff0f0fcfc3f00ff0000c3f030fc0f0f3fc
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ff3fffc3ff303ccc33f33c3fffffd00f0bf0fdfc0f4f0fdfcff40fc2
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 16257535557
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f33c3fff0fd00f080f33003c7f03d000c3f030fc0f0f0fd
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 16257535597
noncomputable def c1082t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ff00f080f330cfcff03d3c3f7f03c000c3f030003c7f0fd
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1082t⟩
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082t.values = true := by
  decide +kernel
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 16257559217
noncomputable def c1083t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fc0f330cfcc03c2000c000f1fc0f7f033
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1083t⟩
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083t.values = true := by
  decide +kernel
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 16257575257
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fdfc0f7c0fd03fc4ffcc003c7c03d3cf30fff03c330f3f0000c0f0f003fc00fcc
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3c3fcf3ff0cfcc0fc203ccc3ff3ffff7cffd0fff7f3fdf0ff433fd03ff403c2
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 16257575337
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f33c3fffc3d00f080f333c33000f1000c00c0c0cc33f03d
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0ccc00), (unpackWindows 3 3 2 0xf0c0), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 16257575437
noncomputable def c1086t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3fc0f330cfcff0fdfc0f4f0fd00f0bf3fc0cff0f3fc3c3f00030fc0c3f03cfc3f000f1
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1086t⟩
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086t.values = true := by
  decide +kernel
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 16257575457
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fc0f330cfcff03d000c0f0fc003c403c2
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 16257575537
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1fc0f43ffc3fff000f10cff0f3fc000c00ff03c3f00ffc
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc3ff33c3fcf3ff03f080f33fcff7fffd00f0833f3
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 16257575557
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff40ff1fc0f7f0fd03ff0fffc000c0f0fc3cff000f1
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc3ff33c3fcf3ff03f080f330fff7fffd00f0833f3
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 16257575597
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cff7f3fdfc3f7f03d3c3f433fd3fff00ffc0fff033fc000c0f0fc3cff000f1
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff3fffcf3ff3c3fc33ff03ffc33f303fcc03c23fff7fffd03ccc3ff3
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 16257583217
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff433fd3cff7f3fdfc0f4f0fd000c000f103fc7f0fd
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc3ff33c3fcf3ff03f080f333fff7fffd00f0833f3
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 16257599217
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xf0ff03ccc33f3fc0f40030003c403c2
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 17543847217
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33f3c3fc333f03ccc33f33ccfff0c200f0800f1000c3c0313c30bf00e
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 17556647237
noncomputable def c1094tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cc3c03f0cfc333000c30300cc00f0
noncomputable def c1094tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1f3c43f13fc40f10c30f0cfc30cf1
noncomputable def c1094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c1094tll c1094tlr
noncomputable def c1094trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcefc3bcce0f3bfc2fc0bcc20f0bc0e
noncomputable def c1094trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3f0ccccf33fcfc3f
noncomputable def c1094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1094trl c1094trr
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1094t⟩
theorem c1094tll_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tll.values = true := by
  decide +kernel
theorem c1094tlr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tlr.values = true := by
  decide +kernel
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c1094tll c1094tlr (by decide +kernel) c1094tll_closed c1094tlr_closed
theorem c1094trl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094trl.values = true := by
  decide +kernel
theorem c1094trr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094trr.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1094trl c1094trr (by decide +kernel) c1094trl_closed c1094trr_closed
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 17556647337
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0bfc2f00bf02f308f0cfc30c0c00c000cf0300f1
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff0fcf3ffcfccf33fcffcefc3bcce0cccc3f
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 17556647377
noncomputable def c1096tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xbf0c03c7c0c00c000c3030f0c
noncomputable def c1096tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc38c0ef03bfc2fc0bcc20f0800e
noncomputable def c1096tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1096tll c1096tlr
noncomputable def c1096trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf33fccfc33ff3803330cc333
noncomputable def c1096trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3fcfff330fcf3f
noncomputable def c1096tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1096trl c1096trr
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1096t⟩
theorem c1096tll_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tll.values = true := by
  decide +kernel
theorem c1096tlr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tlr.values = true := by
  decide +kernel
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1096tll c1096tlr (by decide +kernel) c1096tll_closed c1096tlr_closed
theorem c1096trl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096trl.values = true := by
  decide +kernel
theorem c1096trr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096trr.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1096trl c1096trr (by decide +kernel) c1096trl_closed c1096trr_closed
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 17556647457
noncomputable def c1097tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c033030f033c
noncomputable def c1097tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30bc02fc08ff103c4cf1f3c7ff1
noncomputable def c1097tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1097tll c1097tlr
noncomputable def c1097trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff383ce3f38cceff0bc0efc3bcce
noncomputable def c1097trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f33ccff330fcf3f
noncomputable def c1097tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1097trl c1097trr
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1097t⟩
theorem c1097tll_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tll.values = true := by
  decide +kernel
theorem c1097tlr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tlr.values = true := by
  decide +kernel
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1097tll c1097tlr (by decide +kernel) c1097tll_closed c1097tlr_closed
theorem c1097trl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097trl.values = true := by
  decide +kernel
theorem c1097trr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097trr.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1097trl c1097trr (by decide +kernel) c1097trl_closed c1097trr_closed
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 17556647537
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc083f1f00bffc0ff0ffc03c4cfcfcf00fcf0f00300fc0c3c3cf3cfc
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0fcff330fcf3f0ccfcceff3bc0e0f0bfc2fc38cf3
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 17556647577
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0bfc2030bc02fc0bcc2fcf033c3cf0c3c00c0330f0f00f1
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cfcc3ff0fff3f33cffce0cccccefc380cef338ff3
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 17572663217
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0c23c337f0cdfc00800f1000c3f030c00c7c00d
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff0cfccf03ffc0fc0f33fc0f8f333fcccff0f3
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 17572671217
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f0bc3c2fc337c0cd3c33403c20033400f1c03c73030000c03030fc0c300cd
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3ff33f3ffccc33f3fcfcf0f33f3ccff03ec00fbc03e03cccff33
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 17572679217
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00fcf0fffc0f80f330cfcff0cdcc00800f1000c3f0303c33403c2
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 17572703217
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5ac53024cda00016380998074c3500123a62d34000006530200018b58a040005316b25000000006026d580001800000000ca053368003a2d
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2678b437bc004806599b00136b1666c099e2cedb70001629920c09980036974cf74c5a109336d31675a0000329920c099e2d6697
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1322265962554) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1d314c5b16b0074b58a01940018000), (unpackWindows 4 3 5 0x26699b40048000), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1322265962554) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 17572719217
noncomputable def c1104t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0ff3ccfff33f0cfcff03e03ccc333ffc30bf0cd3c30800f1000c3f0303c33403c2
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1104t⟩
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104t.values = true := by
  decide +kernel
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 17572751217
noncomputable def c1105t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fff03e03ccc33f33c3f7f0fd000c3f030003c403c2
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1105t⟩
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105t.values = true := by
  decide +kernel
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 17572759217
noncomputable def c1106t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03f3c3fc33f3fc0f80f333c0fff0fdfc00800f1000c3f0303c3f403c2
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1106t⟩
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106t.values = true := by
  decide +kernel
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 17588647237
noncomputable def c1107tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc3333ccc0f300cc00c000cc0330cc
noncomputable def c1107tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2f3083c2cf0bc02ff300f1c3c4cc2
noncomputable def c1107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1107tll c1107tlr
noncomputable def c1107trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3333cc333f0fbcfefffb333
noncomputable def c1107trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fc33fffccc3ff0ff33f
noncomputable def c1107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1107trl c1107trr
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1107t⟩
theorem c1107tll_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tll.values = true := by
  decide +kernel
theorem c1107tlr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tlr.values = true := by
  decide +kernel
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1107tll c1107tlr (by decide +kernel) c1107tll_closed c1107tlr_closed
theorem c1107trl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107trl.values = true := by
  decide +kernel
theorem c1107trr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107trr.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1107trl c1107trr (by decide +kernel) c1107trl_closed c1107trr_closed
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 17588647337
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc2f00bf02ff33ccc3f300f1fc3030c3c30c0c00c000cf030ccc
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cfcc3ff0fff3f33cfffe0ccff3eff0bc3ef3f8ff3
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 17588647377
noncomputable def c1109tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13f33fcc03c4ccc00c00f00333ccc
noncomputable def c1109tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cf83c20c0bf02f30bfc2
noncomputable def c1109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1109tll c1109tlr
noncomputable def c1109trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cccf33fcccc33f3fbffe00cfc33
noncomputable def c1109trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3fcfff330fcf3f
noncomputable def c1109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1109trl c1109trr
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1109t⟩
theorem c1109tll_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tll.values = true := by
  decide +kernel
theorem c1109tlr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tlr.values = true := by
  decide +kernel
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1109tll c1109tlr (by decide +kernel) c1109tll_closed c1109tlr_closed
theorem c1109trl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109trl.values = true := by
  decide +kernel
theorem c1109trr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109trr.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1109trl c1109trr (by decide +kernel) c1109trl_closed c1109trr_closed
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 17588647537
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcc3ff0ffcff0ccccf3f0fbcfefff8ff3
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 17588647577
noncomputable def c1111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020f0bffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcff330ffc3ffff8333f3f83fe3ff8cf3
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1111t⟩
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tl.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tr.values = true := by
  decide +kernel
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 21377447237
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f0bc3c200f0800f1c03c703c23cf3033ccccf30c0cc000c3000cf0333f3cc
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fcf3f30cfcf33f3fcfcf3f333fccfcf33c3ccccf330fccfff33
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part192
