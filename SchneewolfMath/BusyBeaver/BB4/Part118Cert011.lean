import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1034M : Machine 4 := unpackMachine4 424689337
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30730c10c0073001003043330cccc33030000c0303000cc0c00c
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cfb3003000f8c03e00cf80ccd3333400cd0f3073cc130334c032
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 424769337
noncomputable def c1035tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303333ff0300300ff00cfc333f00ffc33f3003cc03f300ccc000300c0c33030cccc003f0
noncomputable def c1035tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc10cf0733c10f30730c1033073cc1003043001cc0040fcc00f30c3cc33f3030c1
noncomputable def c1035tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52428) c1035tll c1035tlr
noncomputable def c1035trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ff733fd03ff73cfd333f43cfd0cff730fd303f430fdcfcf73fc1cc0f7333d003f40cfd
noncomputable def c1035trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300303ff8cffe00ff8c0fe333f8c3fe03cf8033e30cf8003ecfff4c032300f8cf3e
noncomputable def c1035tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1035trl c1035trr
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1035t⟩
theorem c1035tll_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tll.values = true := by
  decide +kernel
theorem c1035tlr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tlr.values = true := by
  decide +kernel
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52428) c1035tll c1035tlr (by decide +kernel) c1035tll_closed c1035tlr_closed
theorem c1035trl_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035trl.values = true := by
  decide +kernel
theorem c1035trr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035trr.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1035trl c1035trr (by decide +kernel) c1035trl_closed c1035trr_closed
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 424777337
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc1003300c00c303030c0c01
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f03e03fb0fec3f70323f04c3d03f403e
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 424641357
noncomputable def c1037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c03c304032c0cb001300700c00c000c00040c1
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1037t⟩
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  decide +kernel
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 424641397
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00c003e0000c30030c00400c1000c0000c30030c032
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 424689437
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c1cc3043001cc00400c10ccc33330000c3303000cc0c03c
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33ecc00c003e300f8033e03334cccd0f3073cc130334c032
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 424705437
noncomputable def c1040tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffc003cc0f3cf000c0c3033c0ff0
noncomputable def c1040tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3f04c0d03370c13cf0c010304cc1
noncomputable def c1040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c1040tll c1040tlr
noncomputable def c1040trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303eccc8f3200fb0320f373cd3f34332
noncomputable def c1040trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0cc03ccfb0fecff8cc3
noncomputable def c1040tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1040trl c1040trr
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1040t⟩
theorem c1040tll_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tll.values = true := by
  decide +kernel
theorem c1040tlr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tlr.values = true := by
  decide +kernel
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c1040tll c1040tlr (by decide +kernel) c1040tll_closed c1040tlr_closed
theorem c1040trl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040trl.values = true := by
  decide +kernel
theorem c1040trr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040trr.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1040trl c1040trr (by decide +kernel) c1040trl_closed c1040trr_closed
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 424769437
noncomputable def c1041tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3ff000f303c0fc33f000c0c30f0c0ff0
noncomputable def c1041tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304ffcfff0c01f3f03fc03f30fc33f33fc
noncomputable def c1041tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1041tll c1041tlr
noncomputable def c1041trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfdff04c3d0f073c13f040fd
noncomputable def c1041trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c3f83fecff803e3ff7ffdc0c80fe
noncomputable def c1041tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1041trl c1041trr
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1041t⟩
theorem c1041tll_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tll.values = true := by
  decide +kernel
theorem c1041tlr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tlr.values = true := by
  decide +kernel
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1041tll c1041tlr (by decide +kernel) c1041tll_closed c1041tlr_closed
theorem c1041trl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041trl.values = true := by
  decide +kernel
theorem c1041trr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041trr.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1041trl c1041trr (by decide +kernel) c1041trl_closed c1041trr_closed
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 424777437
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0703c00c0c3000f0c01
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0fec3fb03230f40fdc3f403e
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 424649537
noncomputable def c1043tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc30f000c303003c0cf0
noncomputable def c1043tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c0103043fcc0f00fcc3f33fc
noncomputable def c1043tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c1043tll c1043tlr
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c3fecff80fe00fb03ec3f8fcd0f373cd30343c1cf04fc13337032
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1043t⟩
theorem c1043tll_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tll.values = true := by
  decide +kernel
theorem c1043tlr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tlr.values = true := by
  decide +kernel
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c1043tll c1043tlr (by decide +kernel) c1043tll_closed c1043tlr_closed
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 424657537
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c1c004c01030403cc0f30f000c00f033c0001
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f8c03c0c803e03f83cdcf34c0d3f0400d0334032
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 424665537
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04c0103070c133c003c00c00f0c3c303c
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0300f80fec3fb3cd3f04c0d0f37032
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 424689537
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300303cf8c0fe300cb300d00f34003e0330430010030430f0000c00f30300f033c1
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 424729537
noncomputable def c1047tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc30f000c3c3003c0cf0
noncomputable def c1047tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff33fc3ff3cfcc0f3c3c33f03fc
noncomputable def c1047tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c1047tll c1047tlr
noncomputable def c1047trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4c3d33f73c103070c10f04fc1
noncomputable def c1047trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fe3ff703200fb0fe
noncomputable def c1047tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1047trl c1047trr
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1047t⟩
theorem c1047tll_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tll.values = true := by
  decide +kernel
theorem c1047tlr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tlr.values = true := by
  decide +kernel
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c1047tll c1047tlr (by decide +kernel) c1047tll_closed c1047tlr_closed
theorem c1047trl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047trl.values = true := by
  decide +kernel
theorem c1047trr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047trr.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1047trl c1047trr (by decide +kernel) c1047trl_closed c1047trr_closed
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 424737537
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf04fc1c307c0103043c1c0f3cf000f30f000c00f033c0c01
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fe300c03efff703203f83fdcff4cfd30f7c3df3f4ffd
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 424745537
noncomputable def c1049tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f0c3c3fc3ff000f3cf00fc30f000c00f033c33f0
noncomputable def c1049tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c1fff0c01f0043fccff0cfc03f30fcf3f0ffc
noncomputable def c1049tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1049tll c1049tlr
noncomputable def c1049trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff70320ff73fd3ff7c3d33f7fc1cf04fc130f7cfd
noncomputable def c1049trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03cff8ffefff8cfef3f80fe00fbc3ec3f83fe
noncomputable def c1049tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1049trl c1049trr
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1049t⟩
theorem c1049tll_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tll.values = true := by
  decide +kernel
theorem c1049tlr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tlr.values = true := by
  decide +kernel
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1049tll c1049tlr (by decide +kernel) c1049tll_closed c1049tlr_closed
theorem c1049trl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049trl.values = true := by
  decide +kernel
theorem c1049trr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049trr.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1049trl c1049trr (by decide +kernel) c1049trl_closed c1049trr_closed
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 424769537
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc1cff0c01c3f303c03f03fc3fc03f0cfc30f000c00f033c003c
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030ffb3fe03fb03200fb0fecff4cfd0ff4fc10f073c130f4ffd
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 424777537
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc130f43c103070c1cf0403cc0f30f000c00f033c0c01
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8c0303fb0fe0ff8ffdc0c83fdc3f4cfdcff403e
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 424641557
noncomputable def c1052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300ccc1c0c803e30040c100c003cc0f30c1
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1052t⟩
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  decide +kernel
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 1704641577
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f0c01
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0f8c03303fcf203cb0f233c803e
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 2984641577
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80c1c30700100c003cc0f0c01
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303fcf203cb0f233c803e
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 4264641577
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f300cc0ff3cb0f233c803ec0c80c1c30703c00c003c30040f2
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 10664641577
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203070c1c0c8c0100c003cc0f3c01
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0f8c03303f03e33cbcf200f8c3e
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 11944641577
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03cf00f0000f30030003cc0320c3c83001000c0c03c00304003e
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 15784641577
noncomputable def c1058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc0330ffcf2c3c8cf200fb03203070c1300403000f303cf0040f2
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1058t⟩
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  decide +kernel
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 424641597
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33043cc10030430c1cc304c33c0c004c03c000c0033000cf33001
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc3cf30c30c3cc30c0cc300cf8c33e300c8003e300fb3003
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 488689217
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3040cc1cc00400c10c3043330cccc33030000c0303000cc03001
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cfb3003000f8c03e00cf80ccd3333400cdcf304c00d30334c032
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 488713217
noncomputable def c1061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00cc0300f8032c0c800300340c1c30700100c0001300700d
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1061t⟩
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  decide +kernel
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 488729537
noncomputable def c1062tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3fc0c3cf0f03f000c0c30f0c33f0
noncomputable def c1062tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1fff0c0103073fc33f3cfc0ff0ffc
noncomputable def c1062tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1062tll c1062tlr
noncomputable def c1062trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f70fd33f703dcf04fc100f4c3d
noncomputable def c1062trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fe3ff703200fb0fe
noncomputable def c1062tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1062trl c1062trr
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1062t⟩
theorem c1062tll_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tll.values = true := by
  decide +kernel
theorem c1062tlr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tlr.values = true := by
  decide +kernel
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1062tll c1062tlr (by decide +kernel) c1062tll_closed c1062tlr_closed
theorem c1062trl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062trl.values = true := by
  decide +kernel
theorem c1062trr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062trr.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1062trl c1062trr (by decide +kernel) c1062trl_closed c1062trr_closed
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 488769237
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf040c1c3073ccc3303cc300400ccfc0ff033c003003c30f00fc00cc
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030ffb3fe03fb03200fb0fecff4cfd0ff703d3f0403d30f4ffd
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 488769257
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf070c10f04c010f333cc03040cccfc0ff033c003003c30f00fc30cc
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030ffb3fe03fb03200fb0fecff4cfd0ff4c3d00f703d03f4ffd
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 488769277
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c103070c1cf330cc0f30c013fc03f0cfc30f000c00f033c00cc
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030ffb3fe03fb03200fb0fecff4cfd0ff703d3f0403d30f4ffd
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 488769337
noncomputable def c1066tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333333ff0303300ff00cfc333f00ffc330f0cfcc030f003cc000300ccc333300fcc003f0
noncomputable def c1066tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc1ccf040fc1cf3040cc10f30433c10c307300100304cfcc30f300fcc0c00730c1
noncomputable def c1066tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c1066tll c1066tlr
noncomputable def c1066trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ff733fd03ff4c3fdcf3f403fd0cff4ccfdcc3f40cfdcfcf4c03dcc0f7333d0c3f43cfd
noncomputable def c1066trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300303ff8cffe00ff8c0fe333f8c3fe03cf8033e30cf8003ecfff4c032300f8cf3e
noncomputable def c1066tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1066trl c1066trr
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1066t⟩
theorem c1066tll_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tll.values = true := by
  decide +kernel
theorem c1066tlr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tlr.values = true := by
  decide +kernel
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c1066tll c1066tlr (by decide +kernel) c1066tll_closed c1066tlr_closed
theorem c1066trl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trl.values = true := by
  decide +kernel
theorem c1066trr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trr.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1066trl c1066trr (by decide +kernel) c1066trl_closed c1066trr_closed
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 488769377
noncomputable def c1067tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30010333003cc03f300ff0000c030f0033c000cc
noncomputable def c1067tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf4333d03cf4303d00f040fc1300f4033d
noncomputable def c1067tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1067tll c1067tlr
noncomputable def c1067trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf8033203cc83ffd0f3f403fd0cff4c032
noncomputable def c1067trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c3cc30cf0f3003033f803fe03ff830c3
noncomputable def c1067tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1067trl c1067trr
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1067t⟩
theorem c1067tll_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tll.values = true := by
  decide +kernel
theorem c1067tlr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tlr.values = true := by
  decide +kernel
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1067tll c1067tlr (by decide +kernel) c1067tll_closed c1067tlr_closed
theorem c1067trl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067trl.values = true := by
  decide +kernel
theorem c1067trr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067trr.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1067trl c1067trr (by decide +kernel) c1067trl_closed c1067trr_closed
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 488769397
noncomputable def c1068tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30010333003cc03f300ff0000c030f0033c000cc
noncomputable def c1068tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3d00cf4333d03cf4c03d0030403c103f04303d
noncomputable def c1068tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3073) c1068tll c1068tlr
noncomputable def c1068trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfe00cc80f32000f83ffd0f3f403fd0cff4c032
noncomputable def c1068trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc30c30c3cc30cf0c030300ff80ffecc00c0f03
noncomputable def c1068tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c1068trl c1068trr
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1068t⟩
theorem c1068tll_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tll.values = true := by
  decide +kernel
theorem c1068tlr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tlr.values = true := by
  decide +kernel
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3073) c1068tll c1068tlr (by decide +kernel) c1068tll_closed c1068tlr_closed
theorem c1068trl_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068trl.values = true := by
  decide +kernel
theorem c1068trr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068trr.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c1068trl c1068trr (by decide +kernel) c1068trl_closed c1068trr_closed
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 488769437
noncomputable def c1069tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c3c3003c3cf0
noncomputable def c1069tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30073fc3ff3ffc33f3cfcf0f00fcc3f03fc
noncomputable def c1069tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1069tll c1069tlr
noncomputable def c1069trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f703d30f4cfd3f07fc1c3043c1cf0403d
noncomputable def c1069trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0fe0ffb3fec0c803ecff4ffdfff40fe
noncomputable def c1069tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1069trl c1069trr
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1069t⟩
theorem c1069tll_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tll.values = true := by
  decide +kernel
theorem c1069tlr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tlr.values = true := by
  decide +kernel
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1069tll c1069tlr (by decide +kernel) c1069tll_closed c1069tlr_closed
theorem c1069trl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069trl.values = true := by
  decide +kernel
theorem c1069trr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069trr.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1069trl c1069trr (by decide +kernel) c1069trl_closed c1069trr_closed
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 488769457
noncomputable def c1070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c103070c1cff30fc0ff0c013fc03f0cfc30f000c00f033c00fc
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030ffb3fe03fb03200fb0fecff4cfd0ff703d3f0403d30f4ffd
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1070t⟩
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tl.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 488769477
noncomputable def c1071tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f0cfc3fc3ff003f3cf00fc30f000c00f033c33f0
noncomputable def c1071tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c1fff0c010ff33fc3ff3c01
noncomputable def c1071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1071tll c1071tlr
noncomputable def c1071trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdc0c83fdcff4ffdf0f4cfd00f703d30f7cfd
noncomputable def c1071trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe300c3fecff8ffec3f8cfe30fbc3e03fbcfe
noncomputable def c1071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1071trl c1071trr
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1071t⟩
theorem c1071tll_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tll.values = true := by
  decide +kernel
theorem c1071tlr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tlr.values = true := by
  decide +kernel
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1071tll c1071tlr (by decide +kernel) c1071tll_closed c1071tlr_closed
theorem c1071trl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071trl.values = true := by
  decide +kernel
theorem c1071trr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071trr.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1071trl c1071trr (by decide +kernel) c1071trl_closed c1071trr_closed
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 488769537
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c103070c1cff30fc0ff0c013fc03f0cfc30f000c00f033c00fc
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030ffb3fe03fb03200fb0fecff4cfd0ff703d3f0403d30f4ffd
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 488769557
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c103070c1cff30fc0ff0c013fc03f0cfc30f000c00f033c00fc
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030ffb3fe03fb03200fb0fecff4cfd0ff703d3f0403d30f4ffd
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 488777217
noncomputable def c1074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300f03dc0c803ec304cc100c0c01030403d
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1074t⟩
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  decide +kernel
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 14568785217
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203cb03d33f7cfd03070c100c3c30300403d
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffffe300cc3f0ffb3fe33cbcf200f8ffe
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 8296657217
noncomputable def c1076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd03070c1330400100c303030c0c01
noncomputable def c1076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc03003c03ec334032c0cb03e
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1076t⟩
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tl.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tr.values = true := by
  decide +kernel
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 8296665217
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300c00f00fb0cdc0cb03e33040c1c304c3000c303030040cd
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 8296673217
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300c00f00fb0cdc0cb03e33040c1c304c3000c303030040cd
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 8296689217
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3040cc1cc00400c10c3043330cccc33030000c0303000cc03001
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00cc00f300f8033e30cf8cccd300c8c0cdcf30400cd03334003e
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 8296713217
noncomputable def c1080t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x106c9c4c8b2000881f0001272100c00021084030000e42100c000364e40300080001638002220d92d22c80000e0804580002010000000060004581106900000000c8056438000403
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x41b20220d939106c9c8721084200040000), (unpackWindows 4 3 5 0x11645900020000), c1080t⟩
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080t.values = true := by
  decide +kernel
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 8296737217
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc130f40c1c304cc1f0c0c0100c303030c3c01
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f03e300c00ff3f703203f70fd33f403e
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 8296745217
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc103f40c1c304cc1f0c0c0100c303030c3c01
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc3e300c00f00fb03e33f7cfdc0c8c3e
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 8296777217
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c130040c100c303030c30c1
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f0fe300c00f00fb03e03f70fdc0c80fe
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 8296793217
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x106cdc4c8b2000881f0001372100c00021084030000e42100c000366e40300080001638002220d9ad22c80000e0804580002010000000060004581106900000000c8056438000403
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x41b30220d9b9106cdc8721084200040000), (unpackWindows 4 3 5 0x11645900020000), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 9576641217
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00fc0c803e300c0c1c30700100c00013004032
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 14696689217
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c10330730010030430c10ccc33330000c3303000cc03001
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33003300fcc03e00cf8c33e33334c032cf304c0cd03334003e
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 14696705217
noncomputable def c1087tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1ffc0c010307cf000c0c3033c0ff0
noncomputable def c1087tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320f373cd3f370cd3f04c0d0334ccd
noncomputable def c1087tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1087tll c1087tlr
noncomputable def c1087trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03ccfb0fecffb03eccc8f3200f833e
noncomputable def c1087trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33fccfc03ff30cfc3ff0f03f
noncomputable def c1087tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1087trl c1087trr
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1087t⟩
theorem c1087tll_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tll.values = true := by
  decide +kernel
theorem c1087tlr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tlr.values = true := by
  decide +kernel
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1087tll c1087tlr (by decide +kernel) c1087tll_closed c1087tlr_closed
theorem c1087trl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087trl.values = true := by
  decide +kernel
theorem c1087trr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087trr.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1087trl c1087trr (by decide +kernel) c1087trl_closed c1087trr_closed
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 14696777217
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d0f073c13f040c100c0c3030070c1
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0300fc0fec3f703200fb0fe
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 14696793217
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8b200003820000000c8048b20013abd00093aceb14048d6759b00000000060164780009a0012209d66c00458000201
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24eac8af011609d584c000567561322c80021e7c0005588403590e000100c00021084030000c42100c0004eac403
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872334) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x567504eb3acc009ceacab10c4210840000), (unpackWindows 4 3 5 0x11645900020000), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872334) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 21096657217
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc103070c10f04001c0070f000c00f033c0c01
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f03fb0fe300c032c0c83cd30340cdcf3403e
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 21096665217
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c133c0c0100c00f0c3c00c1
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc3f8c0300fc03e0f373cdc0c80fe
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 21096673217
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf34c0d33373c1c3043c13f04c01cfc0ff033c003003c30f00fc00c1
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fcc0300fc0ffcffb0fe0ff803e3f3703203fb003
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 21096713217
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x116c9c4c8b2000889f0001272100c00021084030000e42100c000364e40300080001638002222d92d22c80000e0804580002010000000060004581116900000000c8056438000403
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x45b20222d939116c9c8721084200040000), (unpackWindows 4 3 5 0x11645900020000), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 21096737217
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff04c3dcf070c10f04fc1f007cf030070f000c00f033c00c1
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff0fe00f80fe300cffdfff43fd33f7cfdcff7032
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 21096777217
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f4fc10f073c130f4c0103070f000c00f033c30c1
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f0ffb3fe300c03e03f8ffd0ff73fdc0cb0fe
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 21096793217
noncomputable def c1096t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x116cdc4c8b2000889f0001372100c00021084030000e42100c000366e40300080001638002222d9ad22c80000e0804580002010000000060004581116900000000c8056438000403
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x45b30222d9b9116cdc8721084200040000), (unpackWindows 4 3 5 0x11645900020000), c1096t⟩
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096t.values = true := by
  decide +kernel
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 22376641217
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fc03ec0f8c03c304cc100c0c010307032
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 744649537
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33040c1c3073fcc3f03fc300703ccfc0ff033c0030c0c3c300fc00fc
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03f803ec0fb0fe3f343cdcf34c0dcf04fc13337032
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 21224673217
noncomputable def c1099tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff033c03f0cfc00f000c0c30f0c30f0
noncomputable def c1099tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03373c103070c10f04fc1
noncomputable def c1099tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1099tll c1099tlr
noncomputable def c1099trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff80fec3fb0320f373cd3f3403e
noncomputable def c1099trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fc0ccc3300fc0ff
noncomputable def c1099tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1099trl c1099trr
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1099t⟩
theorem c1099tll_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tll.values = true := by
  decide +kernel
theorem c1099tlr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tlr.values = true := by
  decide +kernel
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1099tll c1099tlr (by decide +kernel) c1099tll_closed c1099tlr_closed
theorem c1099trl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099trl.values = true := by
  decide +kernel
theorem c1099trr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099trr.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1099trl c1099trr (by decide +kernel) c1099trl_closed c1099trr_closed
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 744689237
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c3330c300400c00c3c3003c300c
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03e03f8ccd0f073c13037032
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 744689257
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cf0c13337032cc30c0100c3c300c300c1
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 744689297
noncomputable def c1102tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300c00c303330cccc0300c00cc30330000c330303c0c0c330
noncomputable def c1102tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc1c330700c10c30730c10c007300130c30330cccc3000c1
noncomputable def c1102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197388) c1102tll c1102tlr
noncomputable def c1102trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e300fb0ccd33334c0320c33730cd0f3073cc1303340ccd
noncomputable def c1102trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333ccc0f3033cf0cf3cc0cc00f3c0cf8c33e300cf00f3
noncomputable def c1102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1102trl c1102trr
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c1102t⟩
theorem c1102tll_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tll.values = true := by
  decide +kernel
theorem c1102tlr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tlr.values = true := by
  decide +kernel
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197388) c1102tll c1102tlr (by decide +kernel) c1102tll_closed c1102tlr_closed
theorem c1102trl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102trl.values = true := by
  decide +kernel
theorem c1102trr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102trr.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1102trl c1102trr (by decide +kernel) c1102trl_closed c1102trr_closed
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 744689357
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c01cf007300100004300103004f00c00c30000c000c0f03030030c30c
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f3cc3cc303330cc8003ecc0cc0032300c830cd0c037300dcc3340332
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 744689397
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33043cc10c30730010030730c130c30f33000c300330000c0f0300ccc03001
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cf3c33cc0cc033e30cf80c33000fb3ccd300c80ccd0c33730cd0f334c03e
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 744689437
noncomputable def c1105tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0cc3c00f300fcc33f3000cc03330000c330303c0c33330
noncomputable def c1105tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c10330730010030430c100cf0c33ccf3c0c03c330f03001
noncomputable def c1105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c1105tll c1105tlr
noncomputable def c1105trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccd33334c0cd0c33730cdcc037330dcf30433c1ccf073f0d
noncomputable def c1105trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccfecc0cc0f3e33cf8c0fe300f8033e30f34c032000f8c33e
noncomputable def c1105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1105trl c1105trr
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1105t⟩
theorem c1105tll_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tll.values = true := by
  decide +kernel
theorem c1105tlr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tlr.values = true := by
  decide +kernel
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c1105tll c1105tlr (by decide +kernel) c1105tll_closed c1105tlr_closed
theorem c1105trl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105trl.values = true := by
  decide +kernel
theorem c1105trr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105trr.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1105trl c1105trr (by decide +kernel) c1105trl_closed c1105trr_closed
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 744689457
noncomputable def c1106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e30cf0323304ccd00f8c01030433c00c3c30ccf30c1
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1106t⟩
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  decide +kernel
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 744689497
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13cf3f3c300433c00c3c30f0f333c
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cc03e3337ccdc0c8c33
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 744689537
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x16438003c250000000c8040003ecf20101178655f008b80f0caac0116c655f00045800020122e0c632ab000055f679022c801e26700458f13790000000006008748000180000137d9e408b8618caac
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x16438000483000937d96f800255f65be22e0c6556f8002000058e22e03c4d6f88b861955be0116cabe1657058f0c655011789be165705b18c6550008cabecb5705807864d5c1786319548b20000382
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 640088877) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x78abed37db0cab1951e26cabf1378f0cc318c6300018000), (unpackWindows 6 3 5 0x8b8008b590e45900020000), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 640088877) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 744689557
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330400c10c30730c130cf03001000c0f03000cf33001
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33033300f8033e30cf8c032cf30430cdcc334003e
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 744697237
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c100c34fc010f0073c01003043001cc004f030000c3c0303c0300c01
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cf30f3000fbc03ecc0cc033230ccb30cdf0c3430cd300cbc332
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 744697257
noncomputable def c1111tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30d0030700c1cf007cc010f004fc01c3004300103004f00c000c0f030f0004cc01
noncomputable def c1111tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f3cc0cc30f3000f8c332f0cc8303300ccb0032300c830cd30c37c30dcc3370332
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c1111t⟩
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tl.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tr.values = true := by
  decide +kernel
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 744697277
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30d30c373c013f00400c10c0040c01000c0f0303c0303c01
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3cc3cfc332000fb3033f00c803320c33730cd300c8c332
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 744697357
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00d0c03400c10f0073c01000343001cc004f00c000c0f030000040c01
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f3cc3cc303330cc8003ecc0cc0032300c830cd00c34c30dcc3340332
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 744697377
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30df0c3400c1cf004fc0100c34f00103004f00c000c0f0300c0043c01
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cf30f30c0fb303ecc0ccc332f0ccbc032cc334c03200cc8003e
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
