import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c1255M : Machine 4 := unpackMachine4 8577835337
noncomputable def c1255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff30ccccf3f03c3cd3c300c1003003033c0ff03030332
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1255t⟩
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  decide +kernel
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 8577835357
noncomputable def c1256tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03000c3030cf000c0c303cc0ff0
noncomputable def c1256tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf37c0d033400dfc300010304c0d
noncomputable def c1256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1256tll c1256tlr
noncomputable def c1256trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf33fccfc330cc803330cc333
noncomputable def c1256trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33cc0f3fcfff3003fc0f
noncomputable def c1256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1256trl c1256trr
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1256t⟩
theorem c1256tll_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tll.values = true := by
  decide +kernel
theorem c1256tlr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tlr.values = true := by
  decide +kernel
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1256tll c1256tlr (by decide +kernel) c1256tll_closed c1256tlr_closed
theorem c1256trl_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256trl.values = true := by
  decide +kernel
theorem c1256trr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256trr.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1256trl c1256trr (by decide +kernel) c1256trl_closed c1256trr_closed
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 8577835397
noncomputable def c1257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c00f33ccff3f03c33203043cd303003033c0ff03c30333
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1257t⟩
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  decide +kernel
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 8577835437
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc13337ff030f0f3c33c3cf000c3c30fcc0ff0
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c30ffc3fccf33ccff33f343320ccfc0f
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 8577835477
noncomputable def c1259tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xfafe3ad6ba3b9f8075ae8077e01d6ba3ebf8075ae8001301b3b73b9f8003ae84bfe01d6ba00005750ea4000e000e640003ea039904f7e00016300000000180face000060000057501804f7f5d41630004806cedc
noncomputable def c1259tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x13dc8075d7d000001cf4740004073d1d0001a80c80409ed750cfc0000000c807bf58003d1d00135d41fd3b9fd6b5ae8077f5ad6ba3ebfd6b5ae8ee7e3ad6ba01df8eb5ae84bff5ad6ba009e8f50cfc
noncomputable def c1259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1305551264488) c1259tll c1259tlr
noncomputable def c1259trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4f723aebf0bbf58ebafc2025e3aebf0809eea03fb200010190e0809e8003fb24f7201ebf0bbf580003824f735ad75f400ed6b5d7defd75ad75f40978eb5d7d4f723ad75f400e8eb5d7d025f5ad75f40000064382
noncomputable def c1259trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x56ba877001201cefac004c073beb027a3aea19c09b800364f026fa80d93c09ed6ba8674f7f5aea0bc0000e7a4834f7e01ea0bd3dcd6bafc2efd75aebf08097d6bafc2003b5aebf08004d6ba83f
noncomputable def c1259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3907760066) c1259trl c1259trr
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4120365456765) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xad743ae803d56b51d6a01d60398073aea1a80c0018000), (unpackWindows 8 3 5 0x4f7e04f400ea7b9025fdfac0048000), c1259t⟩
theorem c1259tll_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tll.values = true := by
  decide +kernel
theorem c1259tlr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tlr.values = true := by
  decide +kernel
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1305551264488) c1259tll c1259tlr (by decide +kernel) c1259tll_closed c1259tlr_closed
theorem c1259trl_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259trl.values = true := by
  decide +kernel
theorem c1259trr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259trr.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3907760066) c1259trl c1259trr (by decide +kernel) c1259trl_closed c1259trr_closed
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4120365456765) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 8577835537
noncomputable def c1260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13cf00fc0304ff000c0cf00fc0c3c
noncomputable def c1260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33cff30cc833333cfc0f
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1260t⟩
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  decide +kernel
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 8577835557
noncomputable def c1261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff30ccccf3f03c3cd03040cd30f003033c0ff03cf0332
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1261t⟩
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  decide +kernel
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 8577835597
noncomputable def c1262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34f3c0304ff000c033033c0c3c
noncomputable def c1262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c0cff33fc0f0ccccf33fcff0f
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1262t⟩
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tl.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tr.values = true := by
  decide +kernel
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 9857835217
noncomputable def c1263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340c13034f0d33c0ff000c0c303cc0001
noncomputable def c1263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf33ccff300c83320ccc00f
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1263t⟩
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tl.values = true := by
  decide +kernel
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tr.values = true := by
  decide +kernel
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 14977835337
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc1f333fcc3c30c0cf033f0cffc3cf03fc3f3000c3c3033c000c
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f33cc3320cccfcdf3343cdff34ff3
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 14977835537
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c1fff00c10ff0cfcf3f0ffcffc03f03fc0cf000c3c30f3c3c3c
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f33cc3320cccfcdf3343cdff34ff3
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 16267435217
noncomputable def c1266tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccbc0cd00f37c032fc00400c1000c330300c3c3f00d
noncomputable def c1266tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff0cfccf03ffc0fc0f33fc038f333fcccff0f3
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1266t⟩
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tl.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tr.values = true := by
  decide +kernel
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 17550635217
noncomputable def c1267t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f33c3fff033cc0ccf03303ccc0332fc03800c1000c030f000f37c033
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1267t⟩
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267t.values = true := by
  decide +kernel
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 17576235217
noncomputable def c1268t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f33c3fcf03efc0f80f330030403cd000c030f0fc0040332
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1268t⟩
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268t.values = true := by
  decide +kernel
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 17582635217
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fff03303ccc33f300f340332000c030f000307f03e
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 17598635217
noncomputable def c1270t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fffc0f80f330cfcc03cd000c030f0003040332
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1270t⟩
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270t.values = true := by
  decide +kernel
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 21377835237
noncomputable def c1271tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf33c0cc0cf33000c000c030f0cc3c0c0cc
noncomputable def c1271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc8c3cdf0f3403cdfcf3000c1c030703cd
noncomputable def c1271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c1271tll c1271tlr
noncomputable def c1271tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3fff3f33c3ff33f3ffccc33f33cfcf3f33f3ccc3f33c3cccc332f0cc80f3333cccff33
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1271t⟩
theorem c1271tll_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tll.values = true := by
  decide +kernel
theorem c1271tlr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tlr.values = true := by
  decide +kernel
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c1271tll c1271tlr (by decide +kernel) c1271tll_closed c1271tlr_closed
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tr.values = true := by
  decide +kernel
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 21377835297
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10f34ccc00c0cf03fc0fcc
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcfffc3f33ccff3c0ff0ff
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 21377835337
noncomputable def c1273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fcff30ccccf3f0fc3cd3f300c10c3003033c0ff03330332
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1273t⟩
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  decide +kernel
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 21377835357
noncomputable def c1274tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3fc00cc33300f000c0c303cc0cf0
noncomputable def c1274tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334f0dfc343c1ff30301030430d
noncomputable def c1274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1274tll c1274tlr
noncomputable def c1274trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cccf33fcccc3300c833200cfc33
noncomputable def c1274trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fcc3f3fcfff300ffc3f
noncomputable def c1274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1274trl c1274trr
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1274t⟩
theorem c1274tll_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tll.values = true := by
  decide +kernel
theorem c1274tlr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tlr.values = true := by
  decide +kernel
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1274tll c1274tlr (by decide +kernel) c1274tll_closed c1274tlr_closed
theorem c1274trl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274trl.values = true := by
  decide +kernel
theorem c1274trr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274trr.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1274trl c1274trr (by decide +kernel) c1274trl_closed c1274trr_closed
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 21377835397
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd3f300c10f04ff000c00f033c0ccc
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f0ccccf33fcc33f
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 21377835437
noncomputable def c1276tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc00f000c3c30fcc0cf0
noncomputable def c1276tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3cfc3ff00fcf0f0f3cfcf0cfc
noncomputable def c1276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1276tll c1276tlr
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33f3fcfc3f3cfc333ff343320f343c13337ccd3f34cf3
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1276t⟩
theorem c1276tll_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tll.values = true := by
  decide +kernel
theorem c1276tlr_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tlr.values = true := by
  decide +kernel
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1276tll c1276tlr (by decide +kernel) c1276tll_closed c1276tlr_closed
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 21377835457
noncomputable def c1277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0dfc34c0d03043c1f0340fc33f0cf000c00f03fc0ffc
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3f30ffc3ffcfccf33fcc3320f37fcd0ccc03f
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1277t⟩
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tl.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 21377835537
noncomputable def c1278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043fc3ff0ff000c0cf00fc0cfc
noncomputable def c1278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf30f343320cccff3
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1278t⟩
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tl.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tr.values = true := by
  decide +kernel
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 21377835557
noncomputable def c1279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f0f34ffc0304ff000c0cf033f0332
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1279t⟩
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  decide +kernel
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 21377835597
noncomputable def c1280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04ffc0304ff000c0cf00fc0cfc
noncomputable def c1280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffcff30cc833333cfc3f
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1280t⟩
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tl.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tr.values = true := by
  decide +kernel
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 22657835217
noncomputable def c1281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffc3f33ccff30cfc3320f34fcd030403033c0ff03334333
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1281t⟩
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  decide +kernel
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 23947435217
noncomputable def c1282tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f37c3cdc033403cdc0f3400c1c030430f0000c03030cc3c000cd
noncomputable def c1282tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cecc338c00e3033bc0ce30ccbc332c00c80332c0ccb000e
noncomputable def c1282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1282tll c1282tlr
noncomputable def c1282trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3ccc3f3303ccf0f3333ccf033330ccff3ceccf38f3ce00ccfc333
noncomputable def c1282trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fcf3f3fcfccf03fcc3cc33f33fccfff330c3cf33f3
noncomputable def c1282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c1282trl c1282trr
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1282t⟩
theorem c1282tll_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tll.values = true := by
  decide +kernel
theorem c1282tlr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tlr.values = true := by
  decide +kernel
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1282tll c1282tlr (by decide +kernel) c1282tll_closed c1282tlr_closed
theorem c1282trl_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282trl.values = true := by
  decide +kernel
theorem c1282trr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282trr.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c1282trl c1282trr (by decide +kernel) c1282trl_closed c1282trr_closed
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 23963435217
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80cd0f3403233c0ff000c0c303cc00c1
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fccf33338fce0cccff3
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 23992235217
noncomputable def c1284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f33f83cd0cc8ff000c0cf00304ffe
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1284t⟩
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  decide +kernel
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 1157035237
noncomputable def c1285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30303f0cfc0ff003c30f000c3030ccc0cf0
noncomputable def c1285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330cc80f20c38fc10304cc10f043cd
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1285t⟩
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tl.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tr.values = true := by
  decide +kernel
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 1160235237
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ccfc0ff030330f000c3030ccc0cf0
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0f20c383cd33043c13f04332
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 1166635237
noncomputable def c1287tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3a39dfd501d78e78f44ef5e39e3d13be5000354c000e000e6400038e78f24000000006014a50000180f2940001433ca780039b0
noncomputable def c1287tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe39dd9e40000073c1df294000d8a7be50073c3d01fc01cef83aff0073be0ef7a39dfd501df007355cef7c01cd5700000003201
noncomputable def c1287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 128461537108) c1287tll c1287tlr
noncomputable def c1287trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b3bd7ba81deceecd3eef7b3bb34f80004ef5eea00013bb347bbe5006c7aaef5e39dd9e4000006438200013c24e0800eceecd3e
noncomputable def c1287trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xef7439deacfbdf0e788ab003439deacc1dd0e77ab3ef7b3c45fe80000e78483ef7b3bd7ba800ecf117fa077b3c45fe81df0e788ab
noncomputable def c1287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 128529161962) c1287trl c1287trr
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 126582486649) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe781cee01cc0018000), (unpackWindows 11 3 5 0x1def81df77bd077a0077bd783afef95e5280038000), c1287t⟩
theorem c1287tll_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287tll.values = true := by
  decide +kernel
theorem c1287tlr_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287tlr.values = true := by
  decide +kernel
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 128461537108) c1287tll c1287tlr (by decide +kernel) c1287tll_closed c1287tlr_closed
theorem c1287trl_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287trl.values = true := by
  decide +kernel
theorem c1287trr_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287trr.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 128529161962) c1287trl c1287trr (by decide +kernel) c1287trl_closed c1287trr_closed
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 126582486649) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 1173035237
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30333f03fc30f000c3030ccc0cf0
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0f20c383cd0304cc13f04332
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 1176235237
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c3c30cf0cfc0ff0ccc0f3000c303030c30f0
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc33203c830e03343cd0304cc13f04032
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 1179435237
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3030cf0cfc0ff0ccc0f3000c303030c30f0
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc33203c830e03343cd0304cc13f04032
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 1182635237
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ccfc0ff030330f000c3030ccc0cf0
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc30e00cc3323304fc10f340f2
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 1189035237
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30333f03fc30f000c3030ccc0cf0
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0f20cf83cd0304cc13f04332
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 1192235237
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30333f03fc30f000c3030ccc0cf0
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0f20cf83cd0304cc13f04332
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 1205035237
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c33c33f03fc00f000c3030ccc30f0
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330cc80f20cf8fc10304cc10f043cd
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 1208235237
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30333f03fc30f000c3030ccc0cf0
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0f20cf83cd0304cc13f04332
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 1211435237
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30333f03fc30f000c3030ccc0cf0
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0f20cf83cd0304cc13f04332
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 2433835257
noncomputable def c1297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3001cc04c0c3fc3ff03c30cf0f3c3f3000c3c3003c03f0
noncomputable def c1297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc30f0cc8f3203c83cd3f373c1c3043c13334c32
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1297t⟩
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tl.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tr.values = true := by
  decide +kernel
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 3713835257
noncomputable def c1298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc040c13030f0cc007cf03fc3f3000c3c3033c3ff0
noncomputable def c1298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3c3323cc80f20f34fcd0f073c13334c32
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1298t⟩
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tl.values = true := by
  decide +kernel
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tr.values = true := by
  decide +kernel
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 8833835257
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3001cc07ff03030f0c33c3cf000c3c30fcc0ff0
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3c3323cc80f20f34fcdc3073c13334c32
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 10113835257
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0073013c33ff03030001f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3cf3230c833203c83cd3f340cdc3073c13334032
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 11393835257
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3001cc04c0c3fc3ff03c33f3033c3c3000c0c303cc3cf0
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3cf3230c833203c83cd3f340cdc3073c13334032
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 12673835257
noncomputable def c1302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc040c13030f0cc007cf03fc3f3000c3c3033c3ff0
noncomputable def c1302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3cf3203c80333f34c32cf04ccd0f34332
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1302t⟩
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tl.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tr.values = true := by
  decide +kernel
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 15233835257
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3001cc07ff03030f0c33c3cf000c3c30fcc0ff0
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cfc3323cc80f20f34fcdc3073c13334c32
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 21633835257
noncomputable def c1304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc007301ffc0c0c3c30cf0f3c3f3000c3c3003c0ff0
noncomputable def c1304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33f0cc8f3203c83cd3f373c1c3043c13334c32
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1304t⟩
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tl.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tr.values = true := by
  decide +kernel
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 22913835257
noncomputable def c1305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3001cc07ff03030f0c33c3cf000c3c30fcc0ff0
noncomputable def c1305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cfc3323cc80f20f34fcdc3073c13334c32
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1305t⟩
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tl.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tr.values = true := by
  decide +kernel
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 24193835257
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3001cc07ff03030f0c33c3cf000c3c30fcc0ff0
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cfc3323cc80f20f34fcdc3073c13334c32
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 1160235277
noncomputable def c1307tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c030f0cc3c33330000c33030cf0c33f30
noncomputable def c1307tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf033f00c0f033300cccfc33ff00c030f00c
noncomputable def c1307tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c1307tllll c1307tlllr
noncomputable def c1307tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc303f0ccfc30f30cff030330cccc33f30c
noncomputable def c1307tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c070c01c0c073fcccc3333cccccf330001
noncomputable def c1307tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261900) c1307tllrl c1307tllrr
noncomputable def c1307tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64524) c1307tlll c1307tllr
noncomputable def c1307tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0037000d300370fc1c03070cc1c0f04000d
noncomputable def c1307tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c34c30df0c34030dc3034cc0df3037030d
noncomputable def c1307tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c1307tlrll c1307tlrlr
noncomputable def c1307tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33370ccd33334c0cd33c37cf0dc0337c0cd
noncomputable def c1307tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cbcfcd300cb0fcdc0f34c3cdf0f34cfcd
noncomputable def c1307tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1307tlrrl c1307tlrrr
noncomputable def c1307tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200461) c1307tlrl c1307tlrr
noncomputable def c1307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1307tll c1307tlr
noncomputable def c1307trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cbcf32003cbc332f30c8033230cc8cf32
noncomputable def c1307trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c8ccf2f33cbf0f20c3cb30f23c3c80cf2
noncomputable def c1307trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1307trlll c1307trllr
noncomputable def c1307trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303bcff23003bc3f23f3cbfcf230fc8cff2
noncomputable def c1307trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33b30ce3c33bc0ce33c3800ce3033830ce
noncomputable def c1307trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c1307trlrl c1307trlrr
noncomputable def c1307trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1307trll c1307trlr
noncomputable def c1307trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3bfcce30f3b3cce3333bccce0f338fcce
noncomputable def c1307trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330cff033030cf3033300cfc0330c0ccf033
noncomputable def c1307trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1307trrll c1307trrlr
noncomputable def c1307trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccfc3330cccffc330f0cf3c333f0ccc333
noncomputable def c1307trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffccf3f333fccfcf33fcccc0f3333ccc3f33
noncomputable def c1307trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c1307trrrl c1307trrrr
noncomputable def c1307trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248883) c1307trrl c1307trrr
noncomputable def c1307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c1307trl c1307trr
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 7 3 2 0x3f3f30fc300), c1307t⟩
theorem c1307tllll_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tllll.values = true := by
  decide +kernel
theorem c1307tlllr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlllr.values = true := by
  decide +kernel
theorem c1307tlll_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c1307tllll c1307tlllr (by decide +kernel) c1307tllll_closed c1307tlllr_closed
theorem c1307tllrl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tllrl.values = true := by
  decide +kernel
theorem c1307tllrr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tllrr.values = true := by
  decide +kernel
theorem c1307tllr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261900) c1307tllrl c1307tllrr (by decide +kernel) c1307tllrl_closed c1307tllrr_closed
theorem c1307tll_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64524) c1307tlll c1307tllr (by decide +kernel) c1307tlll_closed c1307tllr_closed
theorem c1307tlrll_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlrll.values = true := by
  decide +kernel
theorem c1307tlrlr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlrlr.values = true := by
  decide +kernel
theorem c1307tlrl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c1307tlrll c1307tlrlr (by decide +kernel) c1307tlrll_closed c1307tlrlr_closed
theorem c1307tlrrl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlrrl.values = true := by
  decide +kernel
theorem c1307tlrrr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlrrr.values = true := by
  decide +kernel
theorem c1307tlrr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1307tlrrl c1307tlrrr (by decide +kernel) c1307tlrrl_closed c1307tlrrr_closed
theorem c1307tlr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200461) c1307tlrl c1307tlrr (by decide +kernel) c1307tlrl_closed c1307tlrr_closed
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1307tll c1307tlr (by decide +kernel) c1307tll_closed c1307tlr_closed
theorem c1307trlll_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trlll.values = true := by
  decide +kernel
theorem c1307trllr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trllr.values = true := by
  decide +kernel
theorem c1307trll_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1307trlll c1307trllr (by decide +kernel) c1307trlll_closed c1307trllr_closed
theorem c1307trlrl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trlrl.values = true := by
  decide +kernel
theorem c1307trlrr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trlrr.values = true := by
  decide +kernel
theorem c1307trlr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c1307trlrl c1307trlrr (by decide +kernel) c1307trlrl_closed c1307trlrr_closed
theorem c1307trl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1307trll c1307trlr (by decide +kernel) c1307trll_closed c1307trlr_closed
theorem c1307trrll_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trrll.values = true := by
  decide +kernel
theorem c1307trrlr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trrlr.values = true := by
  decide +kernel
theorem c1307trrl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1307trrll c1307trrlr (by decide +kernel) c1307trrll_closed c1307trrlr_closed
theorem c1307trrrl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trrrl.values = true := by
  decide +kernel
theorem c1307trrrr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trrrr.values = true := by
  decide +kernel
theorem c1307trrr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c1307trrrl c1307trrrr (by decide +kernel) c1307trrrl_closed c1307trrrr_closed
theorem c1307trr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248883) c1307trrl c1307trrr (by decide +kernel) c1307trrl_closed c1307trrr_closed
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c1307trl c1307trr (by decide +kernel) c1307trl_closed c1307trr_closed
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 1163435277
noncomputable def c1308tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc33300c0cc33330c0c3c330f0000c03030cc0c0300c
noncomputable def c1308tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcdcc33000c1c0307ff0c0fc333f0c3fc3030cc
noncomputable def c1308tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c1308tlll c1308tllr
noncomputable def c1308tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0ccb0032300c80332c0f34c3cd30337c0cd00f37c3cd
noncomputable def c1308tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf2033cb0cf2333c8c0f2f0cc800f2c03cbc0f2
noncomputable def c1308tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1308tlrl c1308tlrr
noncomputable def c1308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1308tll c1308tlr
noncomputable def c1308trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c3bc3f230038030e00fcb03f2cf3c8fcf2ff3c8c3f2
noncomputable def c1308trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccce0333b0cce33338cf0ef0c380f0ec3c3bcf0e
noncomputable def c1308trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c1308trll c1308trlr
noncomputable def c1308trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333330ccfc3330cccc0333cf338fcceff33b0333
noncomputable def c1308trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff330fccf3f333fccccf33fcccc0f33c3ccfcf33
noncomputable def c1308trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c1308trrl c1308trrr
noncomputable def c1308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1308trl c1308trr
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1308t⟩
theorem c1308tlll_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tlll.values = true := by
  decide +kernel
theorem c1308tllr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tllr.values = true := by
  decide +kernel
theorem c1308tll_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c1308tlll c1308tllr (by decide +kernel) c1308tlll_closed c1308tllr_closed
theorem c1308tlrl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tlrl.values = true := by
  decide +kernel
theorem c1308tlrr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tlrr.values = true := by
  decide +kernel
theorem c1308tlr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1308tlrl c1308tlrr (by decide +kernel) c1308tlrl_closed c1308tlrr_closed
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1308tll c1308tlr (by decide +kernel) c1308tll_closed c1308tlr_closed
theorem c1308trll_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trll.values = true := by
  decide +kernel
theorem c1308trlr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trlr.values = true := by
  decide +kernel
theorem c1308trl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c1308trll c1308trlr (by decide +kernel) c1308trll_closed c1308trlr_closed
theorem c1308trrl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trrl.values = true := by
  decide +kernel
theorem c1308trrr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trrr.values = true := by
  decide +kernel
theorem c1308trr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c1308trrl c1308trrr (by decide +kernel) c1308trrl_closed c1308trrr_closed
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1308trl c1308trr (by decide +kernel) c1308trl_closed c1308trr_closed
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 1173035277
noncomputable def c1309tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f00f3c33cf00c3c03f30cfcc330f00ccc33c3000cc33030000c030300f0c33330
noncomputable def c1309tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x334c0cd0030733cccff300cc1cc3303f0ccfc30330ccc0333c0cccc333ccc
noncomputable def c1309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1309tll c1309tlr
noncomputable def c1309trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc8cff2033c8cf32303c8ccf200cc8c032330c8c3cd3333403cd33f34c332
noncomputable def c1309trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f33ccccc03330cccc0f3330f380cce33338cf0e33038c30e30338cfce
noncomputable def c1309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1309trl c1309trr
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1309t⟩
theorem c1309tll_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tll.values = true := by
  decide +kernel
theorem c1309tlr_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tlr.values = true := by
  decide +kernel
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1309tll c1309tlr (by decide +kernel) c1309tll_closed c1309tlr_closed
theorem c1309trl_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309trl.values = true := by
  decide +kernel
theorem c1309trr_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309trr.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1309trl c1309trr (by decide +kernel) c1309trl_closed c1309trr_closed
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 1176235277
noncomputable def c1310tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f300ccc333300fcc03c30000c03030cc0c33c30
noncomputable def c1310tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33300ccf03333f0cc3c03cf0cf3c33ff0
noncomputable def c1310tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12528) c1310tlll c1310tllr
noncomputable def c1310tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0073fcc000073ccc0fc333f0ccc33333cc
noncomputable def c1310tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3043f01cfc0433010f0073c0100c073301
noncomputable def c1310tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208897) c1310tlrl c1310tlrr
noncomputable def c1310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c1310tll c1310tlr
noncomputable def c1310trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c8cfcd000c803cd303340ccd33334c3cd
noncomputable def c1310trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc80cf2333c8cf32330c8033230cc8c0f2
noncomputable def c1310trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c1310trll c1310trlr
noncomputable def c1310trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3338cf0e30338cc0e00038c00e03038c30e
noncomputable def c1310trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccc0f330fccc333330f38cfce00ccf3333
noncomputable def c1310trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c1310trrl c1310trrr
noncomputable def c1310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1310trl c1310trr
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1310t⟩
theorem c1310tlll_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tlll.values = true := by
  decide +kernel
theorem c1310tllr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tllr.values = true := by
  decide +kernel
theorem c1310tll_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12528) c1310tlll c1310tllr (by decide +kernel) c1310tlll_closed c1310tllr_closed
theorem c1310tlrl_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tlrl.values = true := by
  decide +kernel
theorem c1310tlrr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tlrr.values = true := by
  decide +kernel
theorem c1310tlr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208897) c1310tlrl c1310tlrr (by decide +kernel) c1310tlrl_closed c1310tlrr_closed
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c1310tll c1310tlr (by decide +kernel) c1310tll_closed c1310tlr_closed
theorem c1310trll_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trll.values = true := by
  decide +kernel
theorem c1310trlr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trlr.values = true := by
  decide +kernel
theorem c1310trl_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c1310trll c1310trlr (by decide +kernel) c1310trll_closed c1310trlr_closed
theorem c1310trrl_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trrl.values = true := by
  decide +kernel
theorem c1310trrr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trrr.values = true := by
  decide +kernel
theorem c1310trr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c1310trrl c1310trrr (by decide +kernel) c1310trrl_closed c1310trrr_closed
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1310trl c1310trr (by decide +kernel) c1310trl_closed c1310trr_closed
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 1182635277
noncomputable def c1311tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf030330ccffc33cf0ccfc3300ccc3c33f300c3c33c30000c33030cccc03cf0
noncomputable def c1311tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfcd300c803cd30334cccd30f3733cccff3330cc0fc333f0ccf33000c1
noncomputable def c1311tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c1311tll c1311tlr
noncomputable def c1311trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x338c0ce30c38c00e33038cf0e30fc80cf2333c8cf3200cc8c332303c8cff2
noncomputable def c1311trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33cfccf333300ccc333303ccf30330f0cccfce33338c3ce0c0cf3c33
noncomputable def c1311tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c1311trl c1311trr
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1311t⟩
theorem c1311tll_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tll.values = true := by
  decide +kernel
theorem c1311tlr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlr.values = true := by
  decide +kernel
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c1311tll c1311tlr (by decide +kernel) c1311tll_closed c1311tlr_closed
theorem c1311trl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trl.values = true := by
  decide +kernel
theorem c1311trr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trr.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c1311trl c1311trr (by decide +kernel) c1311trl_closed c1311trr_closed
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 1189035277
noncomputable def c1312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc1303343f0ccfc3330cccc030330c000c330300c3c3330c
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333303ccc0cfe333f83333033c8c3f2300c80332303c8c03e
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 4 3 2 0xcc3300), c1312t⟩
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tl.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 1192235277
noncomputable def c1313t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f80f3300cc80cf230fcb3001003043f0c000c030f0cc33003cd
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xcc3300), c1313t⟩
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313t.values = true := by
  decide +kernel
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 1205035277
noncomputable def c1314tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff000fc033f0ccfc03cf0000c030f0cc3c33cf0
noncomputable def c1314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3400c103f0733cc0fc3330cccf3333fcc
noncomputable def c1314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1314tll c1314tlr
noncomputable def c1314trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f8c3f233fc80f3203f34cfcd00cc80cf2
noncomputable def c1314trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccc0f330fcccc3fe303f80cfe333f8cffe
noncomputable def c1314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c1314trl c1314trr
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1314t⟩
theorem c1314tll_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tll.values = true := by
  decide +kernel
theorem c1314tlr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tlr.values = true := by
  decide +kernel
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1314tll c1314tlr (by decide +kernel) c1314tll_closed c1314tlr_closed
theorem c1314trl_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314trl.values = true := by
  decide +kernel
theorem c1314trr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314trr.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c1314trl c1314trr (by decide +kernel) c1314trl_closed c1314trr_closed
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 1208235277
noncomputable def c1315tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc3330cc0cc33330c0fc3033f00ffc030f0000c330300f3c3300c
noncomputable def c1315tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf043fc1cf30403c10cf0730c10330400c1ccf333fcc0c3043cc1
noncomputable def c1315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c1315tll c1315tlr
noncomputable def c1315trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fc8c03e033c8ccf230fc8033203cc80fcd3033403cd300c8c0f2
noncomputable def c1315trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333303cccc3fe33ff83333303f80cfe30cf80f3e33cf8ccfe
noncomputable def c1315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1315trl c1315trr
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1315t⟩
theorem c1315tll_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tll.values = true := by
  decide +kernel
theorem c1315tlr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tlr.values = true := by
  decide +kernel
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c1315tll c1315tlr (by decide +kernel) c1315tll_closed c1315tlr_closed
theorem c1315trl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trl.values = true := by
  decide +kernel
theorem c1315trr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trr.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1315trl c1315trr (by decide +kernel) c1315trl_closed c1315trr_closed
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 1211435277
noncomputable def c1316tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc303f0c0cc33330c3cc33300c3c03030f0000c330300f3c3f00c
noncomputable def c1316tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fccc0cf303ccccf330fccccc330f0cc3fc33ff0c0c333f0cc
noncomputable def c1316tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c1316tlll c1316tllr
noncomputable def c1316tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cbc03230337c0cd00f34ffccfff303fcc3cf33f3cccff3000c1
noncomputable def c1316tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf2cf3c80cf2333cbccf2cc3c8f0f2303cbc0f20c3cbf0f2
noncomputable def c1316tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1316tlrl c1316tlrr
noncomputable def c1316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c1316tll c1316tlr
noncomputable def c1316trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3fc83ff2fcfc80ff233fc833f2ccfc8c3f2ff3c803f2f0fc8f3f2
noncomputable def c1316trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fe033f8cf3ef3cf8c0fef00f8c33e3ffcbfff2300fbc33e
noncomputable def c1316trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1316trll c1316trlr
noncomputable def c1316trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffbf3fef0ff833feccffbfcfe00ffb3cfef33f83cfe3f3f8c3fe
noncomputable def c1316trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33303ccc3333cccccf333cfff8fffe33ffbcffe0fffbfffe
noncomputable def c1316trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c1316trrl c1316trrr
noncomputable def c1316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c1316trl c1316trr
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c1316t⟩
theorem c1316tlll_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tlll.values = true := by
  decide +kernel
theorem c1316tllr_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tllr.values = true := by
  decide +kernel
theorem c1316tll_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c1316tlll c1316tllr (by decide +kernel) c1316tlll_closed c1316tllr_closed
theorem c1316tlrl_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tlrl.values = true := by
  decide +kernel
theorem c1316tlrr_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tlrr.values = true := by
  decide +kernel
theorem c1316tlr_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1316tlrl c1316tlrr (by decide +kernel) c1316tlrl_closed c1316tlrr_closed
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c1316tll c1316tlr (by decide +kernel) c1316tll_closed c1316tlr_closed
theorem c1316trll_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316trll.values = true := by
  decide +kernel
theorem c1316trlr_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316trlr.values = true := by
  decide +kernel
theorem c1316trl_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1316trll c1316trlr (by decide +kernel) c1316trll_closed c1316trlr_closed
theorem c1316trrl_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316trrl.values = true := by
  decide +kernel
theorem c1316trrr_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316trrr.values = true := by
  decide +kernel
theorem c1316trr_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c1316trrl c1316trrr (by decide +kernel) c1316trrl_closed c1316trrr_closed
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c1316trl c1316trr (by decide +kernel) c1316trl_closed c1316trr_closed
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 1214635277
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc80ff200cc800c100f340cf20ff3033ccccf303f0c000c030f0cc3333fcc
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf3ff3ccfcf30f30cfcc0ff303ccc0ffe33ff803fe300f8c0fe30ff830f3
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 2433835297
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x71a1d00000190e080038e34b2401de01c6d300000003201b31e0002c918f78000b2400000000601f66000050c000e000e241ef78000b24
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xefb000364701ec01c674d8fb00004837bec000120c0000e344837bde0025f680038e337da7d980025eaacc780097da63de0025f6acc50000483
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73962370) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6801c40018000), (unpackWindows 8 3 5 0x3becf7bd8f7d98f01defb300038000), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73962370) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 3713835297
noncomputable def c1319tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3400c1c00343f0c000c030f0fc030f3cc
noncomputable def c1319tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033c0f3330fcc3ff23c3cbf0f2033cbc033
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 5 3 2 0x3f3c3f00), c1319t⟩
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tl.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tr.values = true := by
  decide +kernel
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 8833835297
noncomputable def c1320tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c33c0ff00030f3000c0c30f0c3f30
noncomputable def c1320tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0334ccdf337fcc3c33f0cf3300c1
noncomputable def c1320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c1320tll c1320tlr
noncomputable def c1320trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333300cf0330cccff203c8cf2f3cbff2
noncomputable def c1320trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3ff0fc33f30fcfcf00f0c3cf0f
noncomputable def c1320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1320trl c1320trr
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1320t⟩
theorem c1320tll_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tll.values = true := by
  decide +kernel
theorem c1320tlr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tlr.values = true := by
  decide +kernel
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c1320tll c1320tlr (by decide +kernel) c1320tll_closed c1320tlr_closed
theorem c1320trl_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320trl.values = true := by
  decide +kernel
theorem c1320trr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320trr.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1320trl c1320trr (by decide +kernel) c1320trl_closed c1320trr_closed
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 15233835297
noncomputable def c1321tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3320c3c8f3cc0030403cd3c033f00c000c030f0cc0303f0c
noncomputable def c1321tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03ffc03303cccc3f30ffcb3ff23c3cbf0f2033c8c033
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 6 3 2 0xfcfcc3f00), c1321t⟩
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tl.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tr.values = true := by
  decide +kernel
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 21633835297
noncomputable def c1322tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cffc0c0cf033cf000c00f033c0ff0
noncomputable def c1322tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f043cd3f37fcc0330cccf3300c1
noncomputable def c1322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1322tll c1322tlr
noncomputable def c1322trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0cc333ccccff203c8cf2f3cbff2
noncomputable def c1322trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffff3fc3ff33f00ff03f0cfcf3f
noncomputable def c1322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1322trl c1322trr
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1322t⟩
theorem c1322tll_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tll.values = true := by
  decide +kernel
theorem c1322tlr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tlr.values = true := by
  decide +kernel
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1322tll c1322tlr (by decide +kernel) c1322tll_closed c1322tlr_closed
theorem c1322trl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322trl.values = true := by
  decide +kernel
theorem c1322trr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322trr.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1322trl c1322trr (by decide +kernel) c1322trl_closed c1322trr_closed
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 17793835397
noncomputable def c1323tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0c3fc3ff03030cf000c3c30fcc3cf0
noncomputable def c1323tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f37ccd0f340c1fc33cccff30ccd
noncomputable def c1323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1323tll c1323tlr
noncomputable def c1323trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c80f233c8f3230cbc320ccbf32
noncomputable def c1323trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3fffc833300ffc3f
noncomputable def c1323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1323trl c1323trr
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1323t⟩
theorem c1323tll_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tll.values = true := by
  decide +kernel
theorem c1323tlr_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tlr.values = true := by
  decide +kernel
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1323tll c1323tlr (by decide +kernel) c1323tll_closed c1323tlr_closed
theorem c1323trl_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323trl.values = true := by
  decide +kernel
theorem c1323trr_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323trr.values = true := by
  decide +kernel
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1323trl c1323trr (by decide +kernel) c1323trl_closed c1323trr_closed
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
