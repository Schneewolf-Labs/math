import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c1252M : Machine 4 := unpackMachine4 20738307217
noncomputable def c1252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffccc33f0f03f03043cd00c0cf03fc0332
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1252t⟩
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  decide +kernel
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 20738315217
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3c10f343320fc0ff000c00f033c00c1
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f330c3c33f0f03f
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 20738331237
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf3300c1c30700c00c0cf0f3c0ccc
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ffcc8cc3f30f3323ff7ffd0cc8f32
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 20738331257
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f43fdc0f40c1c3040fdf330c0c3330cf000c0c30f3c3001
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f03ff00c003c00ccc33cc8332ccc8c323ff7ffdf0cbf32
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 20738331297
noncomputable def c1256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc332330c0c100c0cf033303fd
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1256t⟩
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  decide +kernel
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 20738331337
noncomputable def c1257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc332330f03f33300c100c0cf00c303fd
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1257t⟩
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  decide +kernel
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 20738331357
noncomputable def c1258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0ff4332330c0c100c0cf0333033d
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1258t⟩
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  decide +kernel
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 20738331397
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04fcc0304ff000c00f033c0ccc
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ff03f0cc8cc33f0c33f
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 20738331437
noncomputable def c1260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc332330cffdf3f43fdfff40c133f3cfcf3c0030f0c0cf0f0f0cfd
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1260t⟩
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  decide +kernel
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 20738331497
noncomputable def c1261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0cc8cc3c0fc0c100c0cf033f03fd
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1261t⟩
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  decide +kernel
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 20738331537
noncomputable def c1262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fccc30ff43323f0c0c10ff0ffc3fc003033c03f033f03c1
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1262t⟩
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  decide +kernel
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 20738331557
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc332330c0c100c0cf033f03fd
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 20738331597
noncomputable def c1264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffcfc30cc8cc3c0fc3c13ff00c13fc003033c03f033f03fd
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1264t⟩
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  decide +kernel
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 20747939217
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff43fd33f7cfdcff40c1c307cf000c0cf0f007c3d
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30f03fc00cc03330cc0ef038f320ccb332fcc8003
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 20779939217
noncomputable def c1266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff43fd33f7cfdcff40c1c307cf000c0cf0f007c3d
noncomputable def c1266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30f03fc00fc03330cc3ef0f8f320ccb332fcc8003
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1266t⟩
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tl.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tr.values = true := by
  decide +kernel
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 20744747217
noncomputable def c1267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd30c83fdcff4ffd03070c100c0cf0f3c303d
noncomputable def c1267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c0ff003f00ccc3333bcceccc8f32fcc8003
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1267t⟩
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tl.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tr.values = true := by
  decide +kernel
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 20747947217
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x320ccb3fd3ff7ffd03070c100c0cf0f3c03fd
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c0ff003300ccc3333bcce3ccbf32c038003
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 20767147217
noncomputable def c1269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83c10ff4ff000c00f033c00c1
noncomputable def c1269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ff03f3f38cc33f0c33f
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1269t⟩
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tl.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tr.values = true := by
  decide +kernel
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 20776747217
noncomputable def c1270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdf0c83fdcff4ffd03070c100c0cf0f3c3c3d
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c0ff003f00ccc333fbcfeccc8f32fcc8003
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1270t⟩
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tl.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 20779947217
noncomputable def c1271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320ccb3fd3ff7ffd03070c100c0cf0f3c03fd
noncomputable def c1271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c0ff003f00ccc333fbcfe3ccbf32f0f8003
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1271t⟩
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tl.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tr.values = true := by
  decide +kernel
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 20799147217
noncomputable def c1272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffcfc33ff8cc3c0fc3320f043fd3fc003033c03f00304cfe
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1272t⟩
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  decide +kernel
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 20738355237
noncomputable def c1273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303f33fc3fd0cc8cc303303cc00c0cf000300c1
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1273t⟩
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  decide +kernel
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 20738355257
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd03f70fdc307fcc030403dcf330cc0f33cf000c0cf00330fcc
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccfff30cc03330f03f000cf32fcc83323ff7ffdcccb003
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 20738355297
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203043c10ff4ff000c0cf00fc03cc
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3ffcfff0ff3f0f03f03fccff
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 20738355337
noncomputable def c1276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccffcfff33f3f0f03fc3fc33203043fd3fc00300cc0cf00f30cc3
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1276t⟩
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  decide +kernel
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 20738355377
noncomputable def c1277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffcfffc3fcfc3c0fccff0cc80c10ff4ff000c0cf00f30cc3
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1277t⟩
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  decide +kernel
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 20738355397
noncomputable def c1278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3320c0c0c10f043fd0fc0ff000c00f033c03cc
noncomputable def c1278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff0ff33fc3ff00ff03f330c3c33f0c0ff
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1278t⟩
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tl.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tr.values = true := by
  decide +kernel
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 20738355437
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0307cfc0ff0ffcf3c3c3c00c3c3033c0cfc
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ff03ff0fccfffff4332f3f43fd3ff4cc3
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 20738355457
noncomputable def c1280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfdc307ffc0307c3dcff3cfc0ff3cf000c0cf033f0ffc
noncomputable def c1280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff30fc03330f03f000cf32fcc83323ff7ffdcccb003
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1280t⟩
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tl.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tr.values = true := by
  decide +kernel
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 20738355497
noncomputable def c1281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cc8cc3c0fc0c100c0cf00ff03fd
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1281t⟩
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  decide +kernel
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 20738355537
noncomputable def c1282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccffcfff03f330cfc3c3fc3fd03043c13fc003033c03f00ff0332
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1282t⟩
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  decide +kernel
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 20738355557
noncomputable def c1283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33ff3ffc0fccc33f0f0ff0ff40c10f04ff000c0cf00ff0332
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1283t⟩
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  decide +kernel
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 20738355577
noncomputable def c1284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33ff3ffc0fccc33f0f0ff0cc80c10ff4ff000c0cf00ff03f2
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1284t⟩
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  decide +kernel
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 20738355597
noncomputable def c1285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203043c10ff4ff000c0cf00fc03fc
noncomputable def c1285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fc3ffcffc0ff0f0cfc3c0ff0ff
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1285t⟩
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tl.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tr.values = true := by
  decide +kernel
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 20738371217
noncomputable def c1286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffcfc30cc8cc3c0fc0c10f043f000c0cf03fc03fd
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1286t⟩
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  decide +kernel
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 20738379217
noncomputable def c1287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff330cfc3c0fc3c10ff4ff000c0cf00304332
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1287t⟩
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  decide +kernel
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 20738387237
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43cc030400c00c0cf03fc00cc
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccffcfff03f0fc8cc33f0f0ff
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 20738387257
noncomputable def c1289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccffcfff03f330cfc3c3fc33203f43fd0f3003033c0ff003043f2
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1289t⟩
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  decide +kernel
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 20738387297
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203043c10ff4ff000c0cf00fc03cc
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fc3ffcffc0ff330cfc3c0ff0ff
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 20738387337
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10ff4ff000c033033c03cc
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccffcfff33f330cfc3c0ff0ff
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 20738387377
noncomputable def c1292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33ff3ffc0fccc33f0f0ff0cc80c10ff4ff000c0cf00f303f2
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1292t⟩
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  decide +kernel
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 20738387397
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc83030f043fd0cc8ff00f30cf000c00f00fc00c1
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff0ff33fc3ff00ff03f330c3c33f0c0ff
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 20738387497
noncomputable def c1294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33ff3ffc0fccc33f0f0ff0cc80c10ff4ff000c0cf00ff03f2
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1294t⟩
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  decide +kernel
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 20738387537
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c10f04ff000c0cf00fc03fc
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccffcfff03f0fc8cc33f0f0ff
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 20738387557
noncomputable def c1296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccffcfff03f330cfc3c3fc3320f043fd0ff003033c0ff003043f2
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1296t⟩
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  decide +kernel
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 20738387577
noncomputable def c1297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33ff3ffc0fccc33f0f0ff0cc80c10ff4ff000c0cf00ff03f2
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1297t⟩
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  decide +kernel
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 20738387597
noncomputable def c1298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83c10ff43323fc03fc00c0cf00fc00c1
noncomputable def c1298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fc3ffcffc0ff0f0cfc3c0ff0ff
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1298t⟩
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tl.values = true := by
  decide +kernel
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tr.values = true := by
  decide +kernel
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 20738395217
noncomputable def c1299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f0f0cfc303fc3320f043fd3fc003033c03f00304cc3
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1299t⟩
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  decide +kernel
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 22027891217
noncomputable def c1300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333f3cff03f0c38cc330fc0cd0cc80c100c033033040f2
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1300t⟩
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  decide +kernel
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 22027971217
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80fd0ff433233043c100c03f00304fc1
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffc3fccffcfff03f0c38cc33f0cc3f
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 22037443217
noncomputable def c1302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccc3c0fc33200c00c1330430e
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1302t⟩
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  decide +kernel
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 22040643217
noncomputable def c1303tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3aa6c8320a4ea7320c829729cc8320a66a7320c8290000c830804003800982900000000600000000320100009830804003b20c829
noncomputable def c1303tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x729c00560a5ca9d60c8299aa758320a4ea70015829729d58320a66a7560c8299aa6c8320a4003d60c8293a9d58320a4ea9d60c829
noncomputable def c1303tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969697638441) c1303tlll c1303tllr
noncomputable def c1303tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54d506426e8000419061e01d506426e94e541909ba00000190e0800041843823aa600560a5ca980158299aa600560a4000013061e
noncomputable def c1303tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x75000048f01d40ac19394e502b064e54d40ac19394e5419064e53940ac26e953502b09ba01d50641939535419064e
noncomputable def c1303tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31409768890) c1303tlrl c1303tlrr
noncomputable def c1303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656168925225) c1303tll c1303tlr
noncomputable def c1303trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54d50641ccd535013073301d50641ccd4e5419073353940002a9c0750130733000e983144c003b20c513000f583144d4e50130733
noncomputable def c1303trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72a6983150dca7260c5439a9c983150cea9a60c543729c002550e6a7000954353940ac1ccd53502b07333a9c002550cea7260c543
noncomputable def c1303trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31409768243) c1303trll c1303trlr
noncomputable def c1303trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3aa7583150cea7560c543729d583150e6a7560c5433aa6c83150dca9b20c5433a9cc83150dca7320c5439a9cc83150e6a9b20c543
noncomputable def c1303trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15350000ad772a6005550e6a9801554353940002b5e6a700155439aa7583150cea70015543729c005550cea98015543
noncomputable def c1303trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969735386435) c1303trrl c1303trrr
noncomputable def c1303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656879822147) c1303trl c1303trr
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939537683) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xa82b0832004c2b06320c4c1800240018000), (unpackWindows 11 3 5 0x1354dca99d539a9ce538ea72a6a539403a80038000), c1303t⟩
theorem c1303tlll_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tlll.values = true := by
  decide +kernel
theorem c1303tllr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tllr.values = true := by
  decide +kernel
theorem c1303tll_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969697638441) c1303tlll c1303tllr (by decide +kernel) c1303tlll_closed c1303tllr_closed
theorem c1303tlrl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tlrl.values = true := by
  decide +kernel
theorem c1303tlrr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tlrr.values = true := by
  decide +kernel
theorem c1303tlr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31409768890) c1303tlrl c1303tlrr (by decide +kernel) c1303tlrl_closed c1303tlrr_closed
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656168925225) c1303tll c1303tlr (by decide +kernel) c1303tll_closed c1303tlr_closed
theorem c1303trll_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303trll.values = true := by
  decide +kernel
theorem c1303trlr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303trlr.values = true := by
  decide +kernel
theorem c1303trl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31409768243) c1303trll c1303trlr (by decide +kernel) c1303trll_closed c1303trlr_closed
theorem c1303trrl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303trrl.values = true := by
  decide +kernel
theorem c1303trrr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303trrr.values = true := by
  decide +kernel
theorem c1303trr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969735386435) c1303trrl c1303trrr (by decide +kernel) c1303trrl_closed c1303trrr_closed
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656879822147) c1303trl c1303trr (by decide +kernel) c1303trl_closed c1303trr_closed
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939537683) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 22047043217
noncomputable def c1304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03f030ccc3c0fc30e000ccc100c00c10cc8303
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1304t⟩
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  decide +kernel
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 22053491217
noncomputable def c1305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3fcfc30cf8cc3c0fc3cd3304fc13fc00300cc0cf00304332
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1305t⟩
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  decide +kernel
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 22053571217
noncomputable def c1306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fccc30cc833e3f0cfc133043c13fc003033c03f003043fd
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1306t⟩
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  decide +kernel
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 22053587217
noncomputable def c1307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8fc10ff40c100c0cf03fc0cc1
noncomputable def c1307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccffcfff03f0cf8cc33f0f0ff
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1307t⟩
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tl.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tr.values = true := by
  decide +kernel
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 22069443217
noncomputable def c1308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fccc33f0f33f0cc83c13f040c100c00f0330433e
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1308t⟩
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  decide +kernel
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 22072643217
noncomputable def c1309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccc3c0fc33200c00c1330433e
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1309t⟩
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  decide +kernel
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 22075891217
noncomputable def c1310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333f3cff03f0cf8cc330fc0cd0cc80c100c033033040f2
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1310t⟩
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  decide +kernel
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 22075971217
noncomputable def c1311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23f040fd0cc8cc100c03f003043c1
noncomputable def c1311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffcf3fc3fcc3f330cfc3c0ff33f
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tl.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tr.values = true := by
  decide +kernel
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 22079043217
noncomputable def c1312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfccc300ff03f0cc833e00c00c133040c3
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1312t⟩
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  decide +kernel
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 23301443257
noncomputable def c1313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccb0320ccb33203070c100c300c0004032
noncomputable def c1313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccc3f30f03f000f003f3c8ccef338c03
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1313t⟩
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tl.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tr.values = true := by
  decide +kernel
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 23301443457
noncomputable def c1314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323cc80c100c303c30070c1
noncomputable def c1314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f330fcc3c0fcccef3c800ec03bcce
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1314t⟩
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tl.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tr.values = true := by
  decide +kernel
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 23304651217
noncomputable def c1315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcc3c0ffccef3c8cce330ff32ccc8f32c03403003070c10cc8cf2
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1315t⟩
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  decide +kernel
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 23304691217
noncomputable def c1316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0ff33f330ccf2333b03f033700dcc3433000c0c300304332
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1316t⟩
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  decide +kernel
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 23304771217
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd0ccb03dc3f43fd3fc00c100c0cf00fc03c1
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ffffffc3fc3ffcff330cfc33fc8cce3f3b03f
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 23317443237
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20f0433233c830c00c00f00fc00c1
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc3ffcffcfff03f3f38cc33f0fc3f
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 23317443257
noncomputable def c1319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3338cc3c0fc33200c030c0304cf2
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1319t⟩
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  decide +kernel
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 23317443277
noncomputable def c1320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cfcc3f330f03ff0fc0ce03c8cf203040300cc030c0cc8cce
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1320t⟩
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  decide +kernel
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 23317443297
noncomputable def c1321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce03c8cf203380c100c03300c30332
noncomputable def c1321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3f330c03fc0ffc3f
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1321t⟩
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tl.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tr.values = true := by
  decide +kernel
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 23317443337
noncomputable def c1322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333ffcfccc3c0ffc3f0cc8cf200c030c0304cce
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1322t⟩
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  decide +kernel
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 23317443357
noncomputable def c1323tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6e0e20101d90dc2aa000000032010001680c804000437071c0000000060000056d018000000dc1c700760370aa8
noncomputable def c1323tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b15686f328003da09cb23b14006f32800042b681e00000190e08000406438200010710e080038009cb2
noncomputable def c1323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054956337) c1323tll c1323tlr
noncomputable def c1323trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7c8000da7000e000d84c003da03613000fb83984c076000048f3b14006e198003da1b8663b15686e19807656d048f
noncomputable def c1323trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x62b35b437bd8ac8000def62a55b437bcec55a1b94301d80dc14ec076437053b3b14006e50d8a90000def
noncomputable def c1323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33511247271) c1323trl c1323trr
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939636838) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1686c00dc2b6dc2b0dc01b856d0dc1d680c0018000), (unpackWindows 4 3 5 0x1d876280038000), c1323t⟩
theorem c1323tll_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tll.values = true := by
  decide +kernel
theorem c1323tlr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tlr.values = true := by
  decide +kernel
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054956337) c1323tll c1323tlr (by decide +kernel) c1323tll_closed c1323tlr_closed
theorem c1323trl_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323trl.values = true := by
  decide +kernel
theorem c1323trr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323trr.values = true := by
  decide +kernel
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33511247271) c1323trl c1323trr (by decide +kernel) c1323trl_closed c1323trr_closed
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939636838) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 23317443397
noncomputable def c1324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf20338cce030433200c03300c300f2
noncomputable def c1324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fc0fcc3f030ccc300ffc3f
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1324t⟩
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tl.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tr.values = true := by
  decide +kernel
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 23317443457
noncomputable def c1325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333ffcff03f3338cc3f0fc33233c80c100c033c330430e
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1325t⟩
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  decide +kernel
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 23317443477
noncomputable def c1326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3338cc3c0fc33200c033c0304cf2
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1326t⟩
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  decide +kernel
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 23317443497
noncomputable def c1327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3338cc3c0fc33200c033c0304cf2
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1327t⟩
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  decide +kernel
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 23317443537
noncomputable def c1328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f38cf23fc8cce03043c100c00f00cf0332
noncomputable def c1328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc3ffcffcfff33f3f0f03ff0fff3f
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1328t⟩
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tl.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tr.values = true := by
  decide +kernel
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 23317443557
noncomputable def c1329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333ffcfccc3c0ffc3f0cc8cf200c033c0304cce
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1329t⟩
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  decide +kernel
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 23317443577
noncomputable def c1330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cfcc3f330f03ff0fc0ce03c8cf203040300cc033c0cc8cce
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1330t⟩
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  decide +kernel
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 23317443597
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce03c8cf203380c100c03300cf0332
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3f330c03fc0ffc3f
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 23320691217
noncomputable def c1332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333ffcfccc3c0ffc3f0cc8cf200c00c10c34cce
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1332t⟩
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  decide +kernel
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 23320771217
noncomputable def c1333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f38cf23fc8cce0f0433d00c00f00304332
noncomputable def c1333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc3ffcffcfff33f3f0f03ff0fff3f
noncomputable def c1333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1333tl c1333tr
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1333t⟩
theorem c1333tl_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tl.values = true := by
  decide +kernel
theorem c1333tr_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tr.values = true := by
  decide +kernel
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1333tl c1333tr (by decide +kernel) c1333tl_closed c1333tr_closed
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 23333443257
noncomputable def c1334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbc320ccb33203070c100c3c0cc004c32
noncomputable def c1334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccc3f30f03f000f003f3c8cfef3fbc03
noncomputable def c1334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1334tl c1334tr
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1334t⟩
theorem c1334tl_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tl.values = true := by
  decide +kernel
theorem c1334tr_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tr.values = true := by
  decide +kernel
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1334tl c1334tr (by decide +kernel) c1334tl_closed c1334tr_closed
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 23333443277
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb3323ccbf32c30703200c3c0c0304332
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f330fcc3c0ff00333fbcfe000cc03
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 23333443337
noncomputable def c1336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303ff0fccf233f8cc3f0300c100c000c3030332
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1336t⟩
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  decide +kernel
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 23333443477
noncomputable def c1337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb3323ccbf32c307c3200c3c3c0304332
noncomputable def c1337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f330fcc3c0ff00333fbcfe000fc03
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1337t⟩
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tl.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tr.values = true := by
  decide +kernel
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 23333443537
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c10cc8ffcfff00c133f3cfc00c03f0f0f03fc
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ffffffc3fc3ffcff330cfc33fc8cfe3ffb03f
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 23336651217
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbc0d0cc8cc100c30300307cc1
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccc3c0fccfe0cf8f3efcfbcfe
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 23349443237
noncomputable def c1340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303ff0fccf233f8cc30f300c100c000c0330332
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1340t⟩
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  decide +kernel
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 23349443277
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cf23fc80fe03043c100c03f00f30332
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc3ffcffcfff03f3ff8cc33f0fc3f
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 23349443297
noncomputable def c1342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8ffe0fc8ff233f83c10cc83cc00c03f00304cf2
noncomputable def c1342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ff3f0f03ff0fccff
noncomputable def c1342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1342tl c1342tr
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1342t⟩
theorem c1342tl_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tl.values = true := by
  decide +kernel
theorem c1342tr_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tr.values = true := by
  decide +kernel
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1342tl c1342tr (by decide +kernel) c1342tl_closed c1342tr_closed
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 23349443337
noncomputable def c1343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe33c8ff233f80c100c03300f30332
noncomputable def c1343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc3ffcffcfff33f3f0f03ff0fff3f
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1343t⟩
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tl.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tr.values = true := by
  decide +kernel
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 23349443377
noncomputable def c1344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcffcfffc3f3f0f03fc3fcffe3fc8cfe0cc80300f300c133c8cc3
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1344t⟩
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  decide +kernel
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 23349443397
noncomputable def c1345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3030ff8ffe03f83f23fc8cfe03c83c10cc83cc00c03f00304cf2
noncomputable def c1345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0ff03f30fcfc3330c3c300fc0ff
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1345t⟩
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tl.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tr.values = true := by
  decide +kernel
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 23349443477
noncomputable def c1346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33f8cc3c0fc33200c03fc0304cf2
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1346t⟩
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  decide +kernel
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 23349443497
noncomputable def c1347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff8cf23fc8cfe03043c100c03f00ff0332
noncomputable def c1347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcffcffcffff0ff0ff330cfc3c0fccff
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1347t⟩
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tl.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tr.values = true := by
  decide +kernel
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 23349443537
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0cc8cf23fc80c100c03f00ff03c1
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcfffc3f330cfc3c0ff0ff
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 23349443557
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8cf23fc83c100c03fc0304332
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcfffc3f330cfc3c0ff0ff
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 23349443577
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0ff8cf20fc8ff203043c100c03f00ff0332
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcffcffcffff0ff0ff330cfc3c0fccff
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 23349443597
noncomputable def c1351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8ffe0fc8ff233f83c10cc83fc00c03f00304cf2
noncomputable def c1351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3ff03f0f0cfc3f0fccff
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1351t⟩
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tl.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tr.values = true := by
  decide +kernel
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 23352691217
noncomputable def c1352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe33c8ff233f83cd00c03300304332
noncomputable def c1352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc3ffcffcfff33f3f0f03ff0fff3f
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1352t⟩
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tl.values = true := by
  decide +kernel
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tr.values = true := by
  decide +kernel
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 23352771217
noncomputable def c1353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0cc8cf23fc83c100c03f003043fd
noncomputable def c1353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcfffc3f330cfc3c0ff0ff
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1353t⟩
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tl.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tr.values = true := by
  decide +kernel
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 1672643277
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20c38cc30304cc100c30300c30332
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 1679043277
noncomputable def c1355tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330c3c3300ccfc000c0c300f0c3c033000c3030ccc03f0
noncomputable def c1355tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323cc8032cf04fc10ccb0c133073ccc3303cc03043c1
noncomputable def c1355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1355tll c1355tlr
noncomputable def c1355trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03030cc030f380030c0c30ecc3b3f2c3c83f200380ce
noncomputable def c1355trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3c3c0cf333c00f303cfc3f30c3c3ff0c30f
noncomputable def c1355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1355trl c1355trr
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1355t⟩
theorem c1355tll_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tll.values = true := by
  decide +kernel
theorem c1355tlr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tlr.values = true := by
  decide +kernel
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1355tll c1355tlr (by decide +kernel) c1355tll_closed c1355tlr_closed
theorem c1355trl_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355trl.values = true := by
  decide +kernel
theorem c1355trr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355trr.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1355trl c1355trr (by decide +kernel) c1355trl_closed c1355trr_closed
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 1685443277
noncomputable def c1356tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc10c304cff0333c0c3f000c30c33033cc00c30000c0c030330c0c0f0
noncomputable def c1356tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c300f0c30c3cc30f03c0cf200c3803320cf043fc1003c80f0e
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1356t⟩
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tl.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tr.values = true := by
  decide +kernel
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 1688643277
noncomputable def c1357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c330cc303030ccc333f0003333000c3030c3c300c
noncomputable def c1357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c323304fc100cb3010304c0100070010c070c1
noncomputable def c1357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1357tll c1357tlr
noncomputable def c1357trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3383cec03830ecc383f2cfc80f2ccc8f32c3c800e
noncomputable def c1357trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ffc3303cf0f330fcc3f00cf03fc0cfc3
noncomputable def c1357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1357trl c1357trr
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1357t⟩
theorem c1357tll_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tll.values = true := by
  decide +kernel
theorem c1357tlr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tlr.values = true := by
  decide +kernel
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1357tll c1357tlr (by decide +kernel) c1357tll_closed c1357tlr_closed
theorem c1357trl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357trl.values = true := by
  decide +kernel
theorem c1357trr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357trr.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1357trl c1357trr (by decide +kernel) c1357trl_closed c1357trr_closed
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 1695043277
noncomputable def c1358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c10f304030c30fc0cff000304cf30303c0cc30000c0c03030cc0ccf0
noncomputable def c1358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c300f0c30c3cc30f03c030e03c3800f20ff040332033c80c03
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1358t⟩
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tl.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tr.values = true := by
  decide +kernel
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 1704643277
noncomputable def c1359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20cf8cc30304cc100c30300c30332
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1359t⟩
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  decide +kernel
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 1717443277
noncomputable def c1360tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa35135e29300002f135c0a35001e29321740078a4c000001ba0700004d6e81c000000006028d4000018085d000006000000f135c0
noncomputable def c1360tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x42f89af0851468003c21042e000f085146e26bc2185d0bc4d7400000003201a3503c4d7421740f135d0a350bc4d740000626b201
noncomputable def c1360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2298962479692) c1360tll c1360tlr
noncomputable def c1360trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6a28000db88008626bbba002001e27780084d789de6a2935e26dae8a4d789b600013590e09a8a00789b6ba2801e26d80080003bba
noncomputable def c1360trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x42ebc4d0bd1468f1342f042e3c4d0bd146af1342f042e000103c00380037136a2989adb8ae8a626b6e2451a000103c003e26b713
noncomputable def c1360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3198140036834) c1360trl c1360trr
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x135e003c2f131e2789ac0018000), (unpackWindows 8 3 5 0x42f7451a8a0010451b0ba28d40000), c1360t⟩
theorem c1360tll_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tll.values = true := by
  decide +kernel
theorem c1360tlr_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tlr.values = true := by
  decide +kernel
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2298962479692) c1360tll c1360tlr (by decide +kernel) c1360tll_closed c1360tlr_closed
theorem c1360trl_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360trl.values = true := by
  decide +kernel
theorem c1360trr_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360trr.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3198140036834) c1360trl c1360trr (by decide +kernel) c1360trl_closed c1360trr_closed
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 1720643277
noncomputable def c1361tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3300c0c3330cc3c33f000c3030ccc000c
noncomputable def c1361tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332cf04fc100c8cc1cf300c1c3043c1
noncomputable def c1361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1361tll c1361tlr
noncomputable def c1361trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff833eccf80fe0fcb3f23cc80f2c3c803e
noncomputable def c1361trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333cfc33c0ccc3f30ffc3
noncomputable def c1361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1361trl c1361trr
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1361t⟩
theorem c1361tll_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tll.values = true := by
  decide +kernel
theorem c1361tlr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tlr.values = true := by
  decide +kernel
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1361tll c1361tlr (by decide +kernel) c1361tll_closed c1361tlr_closed
theorem c1361trl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361trl.values = true := by
  decide +kernel
theorem c1361trr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361trr.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1361trl c1361trr (by decide +kernel) c1361trl_closed c1361trr_closed
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 1727043277
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330433c100c3000c10c304ccf030fc00330000c0c030303c0cff0
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3c0cc30f30c300f00cf80f3e00cc800f2033c830c3
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 2946243277
noncomputable def c1363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100c8f0cc0040c1303030c00c000cc03330c
noncomputable def c1363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3303cc03f00ccc33cc80f230c8332cccb0f2
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1363t⟩
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  decide +kernel
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 4226243277
noncomputable def c1364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323c300c1c30430c00c000cc03330c
noncomputable def c1364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f300ccc3f30c0f20ccb3323ccb0f2
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1364t⟩
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tl.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tr.values = true := by
  decide +kernel
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 5506251277
noncomputable def c1365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3303f0030cc80f2300c0c1033400c00c0c300c30032
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1365t⟩
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  decide +kernel
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 5506259277
noncomputable def c1366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f300ccc303c80320ccb0030034001030400c00c0c300c300cd
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1366t⟩
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  decide +kernel
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 5506275277
noncomputable def c1367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f000f003330c0cd0cc830c00c0c3003040f2
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1367t⟩
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  decide +kernel
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 5506291277
noncomputable def c1368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f330cc0fcc0c0f2c00f0c3033430c030433000c0c303cc0332
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1368t⟩
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  decide +kernel
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 5506299277
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320c040c1033400c00c0c303cc030c
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc30ccc3303f30303cb003300cf03
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 5506307277
noncomputable def c1370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00ccc303040cd00c0c300c30332
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1370t⟩
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  decide +kernel
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 5506315277
noncomputable def c1371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f330cc0fcc0f0030c0f0c30cc80c10334f3000c0c300c300f2
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1371t⟩
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  decide +kernel
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 5506331277
noncomputable def c1372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd3c300c1c304c0c0c3000c00c0c30c03330c
noncomputable def c1372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3303f003300ccc33cc80f2c0c8332cccb0f2
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1372t⟩
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  decide +kernel
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 5506355277
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00ccc303040fd00c0c300c30332
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 5506371277
noncomputable def c1374tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12bd5b56c882a156d5b22ea855b56c8bcae00636a012b8018da884ae00636a000055b56c882a000636a212b8008da8bcae00236a000055ae91c00000000600000006e91c04ae00236a2ea80018da8
noncomputable def c1374tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ea855ae97cbcaf8dd5b220a855ae97c04af8dd5b220a863756c8baa18dd5b2212be3756c8bcae8dd5b2012ba3756c884ae8dd5b220a823756c8bcaf56d5b2000023756c8baa08dd5b2000063756c8
noncomputable def c1374tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2279509546696) c1374tlll c1374tllr
noncomputable def c1374tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1505031be415415bab79065756eade415414dab790400036ad2010001bab480657536ade41bcaf8dba5f012be36e97c84af8dba5f20a8636e97c84af56ba5f2f2bd5ae97cbaa18dba5f00000003201
noncomputable def c1374tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x190e0800055a438254240c6eb76579011badd00240c6eb76579031badd0024046eb755096eadadd95e5bab6b7657936adadd0024dab6b7550936adadd0025bab6b75509011badd
noncomputable def c1374tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2574030847553) c1374tlrl c1374tlrr
noncomputable def c1374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80486263164) c1374tll c1374tlr
noncomputable def c1374trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15096eadbba95e4dab6ee80096eadbba0024dab6eeaf2be37cfaa0024000eee950936adbba04af8df3eaa0a8637cfaabaa18df3eaa12bd5bcfaabaa156f3ea812bd5bcfaabcaf56f3eaa12be37cfaa
noncomputable def c1374trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbcaf56d54de0a8237553704af56d54de0a855b5537baa156d54de12bd5b5537000fbab5c4c0038003713000edab5c4e575000040354240c6eeea579031bbba04ae000143d5050000c23
noncomputable def c1374trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2575217384378) c1374trll c1374trlr
noncomputable def c1374trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1505031b8575414046e15e575011b8575415bab615d50536ad85795d4dab615e5756ead85784af8dd54deea8637553704af8dd54def2ba37553704ae8dd54de12ba37553782a18dd54def2be375537
noncomputable def c1374trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x543e0c6ddce57f831b773543fbab5dcd50fb6ad77395fedab5dce57feead77384ae00615be0a8001856fbaa000615be0a8000856f5414000318e5750000c63baa000215bef2b801856f
noncomputable def c1374trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2574030846039) c1374trrl c1374trrr
noncomputable def c1374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206230267191) c1374trl c1374trr
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244210315178) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xc6c08d8018c6ea8dd6adaeead6d5a00200018000), (unpackWindows 11 3 5 0x1795e12b825795e4a8480095d5082a12ba95050000), c1374t⟩
theorem c1374tlll_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tlll.values = true := by
  decide +kernel
theorem c1374tllr_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tllr.values = true := by
  decide +kernel
theorem c1374tll_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2279509546696) c1374tlll c1374tllr (by decide +kernel) c1374tlll_closed c1374tllr_closed
theorem c1374tlrl_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tlrl.values = true := by
  decide +kernel
theorem c1374tlrr_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tlrr.values = true := by
  decide +kernel
theorem c1374tlr_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2574030847553) c1374tlrl c1374tlrr (by decide +kernel) c1374tlrl_closed c1374tlrr_closed
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80486263164) c1374tll c1374tlr (by decide +kernel) c1374tll_closed c1374tlr_closed
theorem c1374trll_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374trll.values = true := by
  decide +kernel
theorem c1374trlr_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374trlr.values = true := by
  decide +kernel
theorem c1374trl_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2575217384378) c1374trll c1374trlr (by decide +kernel) c1374trll_closed c1374trlr_closed
theorem c1374trrl_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374trrl.values = true := by
  decide +kernel
theorem c1374trrr_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374trrr.values = true := by
  decide +kernel
theorem c1374trr_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2574030846039) c1374trrl c1374trrr (by decide +kernel) c1374trrl_closed c1374trrr_closed
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206230267191) c1374trl c1374trr (by decide +kernel) c1374trl_closed c1374trr_closed
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244210315178) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 5506395277
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfd003040cc1003f43f30000c0303003cc0030c
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f00f0cc3c30c03c30c3003c80cf23000c3cc3
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 9346331277
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703d3c300c1c304c0c0c3000c00c0c30c03330c
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc0fc3c8c03330f3323ccb032c3f40320cc80f2
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 14466251277
noncomputable def c1377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334f0c03070c1c03030c00c3c30003330c
noncomputable def c1377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f300ccc3f30c0f20ccb3323ccb0f2
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1377t⟩
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tl.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tr.values = true := by
  decide +kernel
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 14466259277
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c1c034f0c00040c1c03030c00c3c30003330c
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc330ff0f2300ccc3ccc8f3200cb0320cc80f2
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 14466275277
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340c1c3040cd0c3330c00c0c30f0c0f0c
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffcc300ff03f03cb0f20ccb3323cc8cc3
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 14466291277
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0cc80f2330c0c100c3c300c30ccd
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 14466299277
noncomputable def c1381tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2529007095c00243c42570129628e93494a58a3a4d0129007095c00018a3a470000628e934000000006025748000180000001ba470009628e934
noncomputable def c1381tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1290078a5d94a401e29741290f1454994a43c515240090078a5d94ae000f0940000f1454994a43c42570000000320104ae000f0940090f14549
noncomputable def c1381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79741127004) c1381tll c1381tlr
noncomputable def c1381trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9628a6ca04a58a29b281290078bc294a401e2f08000628a6ca04a43c52eea5290f14bba00018a28e080090003bba00243c52eea5290003bc2
noncomputable def c1381trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x94ae000e18e5268f1472b04ae01e214e52b8078853000e3c51cac0068f1472b04ae000123e52b800048f000e000dc4c1268f1472b
noncomputable def c1381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553729820362) c1381trl c1381trr
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf03c500018000), (unpackWindows 6 3 5 0x252b825794a409480090000), c1381t⟩
theorem c1381tll_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381tll.values = true := by
  decide +kernel
theorem c1381tlr_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381tlr.values = true := by
  decide +kernel
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79741127004) c1381tll c1381tlr (by decide +kernel) c1381tll_closed c1381tlr_closed
theorem c1381trl_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381trl.values = true := by
  decide +kernel
theorem c1381trr_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381trr.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553729820362) c1381trl c1381trr (by decide +kernel) c1381trl_closed c1381trr_closed
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 14466315277
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30430cd3ffc0f3f00ffc0030c0f3c0ff300c3c00c30000c0f0303f0c033f0
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc3f3f0f0fc3cc30c0fc033f03c0c00f2033c83fcd00f340fcd00cc830c3
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 2) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 2) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 2) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 14466331277
noncomputable def c1383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cfd3c33f0c0307c0c0c3000c00c3c30c03330c
noncomputable def c1383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc3fc3c8c03330cf32fcc833200cb032ccc80f2
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1383t⟩
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tl.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tr.values = true := by
  decide +kernel
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 14466355277
noncomputable def c1384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc33203c8cc30304cfd00c3c300c33cfd
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1384t⟩
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  decide +kernel
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 15752643277
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304032c007c01030430ccc3300c00c000c3030f0c
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc3f300fc03330c0f2c3cb33230c83323cc8c0e
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 15755843277
noncomputable def c1386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbc0103070c10c3330c00c000cc030f0c
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc03330fcc303cb0f20ccb3323cc8c0e
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1386t⟩
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tl.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 15765443277
noncomputable def c1387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cc3f03c8c0e300c0c100c830c00c000cf004332
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1387t⟩
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  decide +kernel
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 15771843277
noncomputable def c1388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc330fcc0e03c800e300c0c100c830c00c000cf004332
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1388t⟩
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  decide +kernel
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 15775043277
noncomputable def c1389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc0030038c0e330c0c10cc8c0100c030cf0040f2
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1389t⟩
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  decide +kernel
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 15784643277
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c8c3e330c0c100c030cf004332
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 15787843277
noncomputable def c1391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb0320307f0cf0070c1cc33c0c0c3300c00c000c3030f0c
noncomputable def c1391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc330ffc03f0f8c03330c0f2c3c8f320ccb332fcc8c3e
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1391t⟩
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tl.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tr.values = true := by
  decide +kernel
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 15791043277
noncomputable def c1392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100c8f0cf0040c1303030c00c000cc03330c
noncomputable def c1392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc330fcc03f00ccc303cb0f20ccb3323cc8c3e
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1392t⟩
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tl.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tr.values = true := by
  decide +kernel
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 17026243277
noncomputable def c1393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3040323c33f0c0307c0c0c3300c00c000c303330c
noncomputable def c1393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc3f300fc03330ff3203cb332f0c83323ccb0f2
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1393t⟩
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tl.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tr.values = true := by
  decide +kernel
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 20872643277
noncomputable def c1394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc330fc00e0cc80f2300c001030430c00c000c0330032
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1394t⟩
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  decide +kernel
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 20904643277
noncomputable def c1395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f200f8cc330040c100c030c0330332
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1395t⟩
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  decide +kernel
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 22146251277
noncomputable def c1396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc330fc33203c8c0303040cd00c000c0c30032
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1396t⟩
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  decide +kernel
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 22146331277
noncomputable def c1397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4f0c03070c1303030c00c000cc03330c
noncomputable def c1397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc03330fcc33cc80f2c0c8332cccb0f2
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1397t⟩
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  decide +kernel
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 23461443277
noncomputable def c1398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0c8f0c03070c1303030c00c000cc03330c
noncomputable def c1398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc03330fcc3c3c80feccc8f3203cb0fe
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1398t⟩
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tl.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tr.values = true := by
  decide +kernel
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
