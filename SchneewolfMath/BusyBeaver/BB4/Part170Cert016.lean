import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c1270M : Machine 4 := unpackMachine4 14607837217
noncomputable def c1270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc80fd0ff4c3233c0ff000c0c303cc00f1
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cff0c30f0f3c3033b0030fc8c0e3c3b303
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1270t⟩
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tl.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 15887685217
noncomputable def c1271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccce033b0cec00cc32f0c80f100c0c31c3c4c0e
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1271t⟩
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  decide +kernel
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 21007733217
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0f34c323cc8ff003c40f000c033033c03f1
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0fc33fccff0c3cf0f0033338fcecc0c03f
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 21007757217
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3038f0e03c8c323cc83f20f340f10fc4cf000c00f03fc0032
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc33f00ff03fccff303c30f0033338fce0c0f3c3
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 21007813217
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203c43f10ff43f000c00f033c0ff0
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3ff0030338cce3f3803f
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 21007837217
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3038f0e03c83323cc83f20ff40f10fc4cf000c00f03fc0c32
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc33f00ff03fccff0c30f0f0033338fcecc0f3c3
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 1807845257
noncomputable def c1276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0ec00c0f100c000c00c4c32
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1276t⟩
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  decide +kernel
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 1807845337
noncomputable def c1277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf303b00303c40300030c32
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1277t⟩
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  decide +kernel
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 1807845457
noncomputable def c1278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cf333f003f0c8c0e033c0f1c3c703c00c003c30c4c32
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1278t⟩
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  decide +kernel
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 1807845537
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc4f3f100fc4c0f1f03c433f1c00f3c0f0000f000f0000c30030303c000f1
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cff033fc00f3000cc00f0033c30ce3c338300e0c0cb3032cc03bf0ce
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 3087853217
noncomputable def c1280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf303b003003403003c4c32
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1280t⟩
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  decide +kernel
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 3087893217
noncomputable def c1281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf303b003003403003c4c32
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1281t⟩
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  decide +kernel
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 3087973217
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc733f13cfc7c3f1c0fc4c3f10cfc700f1c00c400f1303c00030003c300f0f03c003f1
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0cfc033cc0cff003cc0033003c00cf3c33830cecc33b3032c00f430320c03bf0ce
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 8207845217
noncomputable def c1283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3033cf0ec00f30330c8f3200c033003c4c0e
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1283t⟩
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  decide +kernel
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 9487845217
noncomputable def c1284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0ec00c0cf30c8cf200c033103c4ff2
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1284t⟩
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  decide +kernel
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 14607845237
noncomputable def c1285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfff03bc32303b003f3c40f133c4c0c00c3030f030c32
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1285t⟩
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  decide +kernel
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 14607845257
noncomputable def c1286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc0ec00c0ff03c70f100c0c0cc0c4c32
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1286t⟩
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  decide +kernel
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 14607845277
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f2cfc8332ccc8f3203c703200c0c0c3c30c32
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc303fccc30f0f3c3cc0c0c30c38f0ec00f0c3
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 14607845297
noncomputable def c1288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff303b00303c40303030c32
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1288t⟩
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  decide +kernel
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 14607845337
noncomputable def c1289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0ec00c0f100c000c3030c32
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1289t⟩
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  decide +kernel
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 14607845457
noncomputable def c1290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff303b00303fc0f130cbc3c00c0c3cf0c7c32
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1290t⟩
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  decide +kernel
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 14607845477
noncomputable def c1291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc0ec00c0ff03c4c3200c0c3cf0f3c32
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1291t⟩
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  decide +kernel
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 14607845497
noncomputable def c1292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff003f00cc3200c0c3c03c4c0e
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1292t⟩
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  decide +kernel
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 15887853217
noncomputable def c1293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfff03bc32303b003f037cf130340f100c303033c4c32
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1293t⟩
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  decide +kernel
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 21007861217
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c43f10034ff000c0cf00fc0031
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0fc0ffc3fcfce30c8c0e333b003
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 21007869217
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30383f10f34c320fc0ff000c00f033c00f1
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc00c03f33383ce3f3b03f
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 21007877217
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c83f10f34ff000c0cf00fc00f1
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3338fcec00c0ff
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 21007893217
noncomputable def c1297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3230383f10f34c320fc0ff000c033033c00f1
noncomputable def c1297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff03fccfc0ffcc0f0c33338fcec00f3c3
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1297t⟩
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tl.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tr.values = true := by
  decide +kernel
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 21007901217
noncomputable def c1298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c83f10f34c323fc033100c0cf00fc00f1
noncomputable def c1298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff0033038cce3f3b03f
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1298t⟩
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tl.values = true := by
  decide +kernel
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tr.values = true := by
  decide +kernel
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 21007909217
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e30c83323cc80f10fc43f000c0cf03fc03cd
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff03fccfc0ff030f0c33f3b003cc0f3c3
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 21007917217
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c3833200c8c323cc80f10fc43f000c0cf03fc03cd
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0ff33f03fc0c3c30c3033f3b003cc0f3c3
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 21007949217
noncomputable def c1301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffc0ffc3ff0033338fcec0fcc320fc43fd3fc003033c03f003c4c0e
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1301t⟩
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  decide +kernel
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 21007973217
noncomputable def c1302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffc0ffc3ff0033338fcec0fcc320fc43fd3fc003033c03f003c4c0e
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1302t⟩
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  decide +kernel
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 21007981217
noncomputable def c1303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffc0ffc3ff0033338fcec0fcc320fc43fd3fc003033c03f003c4c0e
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1303t⟩
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  decide +kernel
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 21007989217
noncomputable def c1304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c38f3230c83320fc80f10fc43f000c0cf03fc03fd
noncomputable def c1304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0ff33f03ff0c30f0f3033f3b003030f3c3
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1304t⟩
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tl.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tr.values = true := by
  decide +kernel
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 21007997217
noncomputable def c1305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e30c83323cc80f10fc43f000c0cf03fc03fd
noncomputable def c1305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0ff33f03ff0c30f0f3033f3b003030f3c3
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1305t⟩
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tl.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tr.values = true := by
  decide +kernel
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 22287893217
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc038f00e0fcc830323c0c8ff3200fc40cf10f3c400f1000c00f300c3c403cd
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff0f3fc00ff300fccf3f0c3ffc00330f0c3cce3fc3830ce3000fc3c3
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 3149765277
noncomputable def c1307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0ec00cc0303c400200c000c00c4c02
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1307t⟩
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  decide +kernel
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 3149765337
noncomputable def c1308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0f100c000c00c4c02
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1308t⟩
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  decide +kernel
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 3149765357
noncomputable def c1309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0f100c000c00c4c02
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1309t⟩
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  decide +kernel
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 3149765377
noncomputable def c1310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0ec00cc0303c400200c000c00c4c02
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1310t⟩
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  decide +kernel
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 3149765537
noncomputable def c1311tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc4c3f1f0fc403f1003c700f1c0fc40031000f3003c303c00030003c300f0f03c30031
noncomputable def c1311tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00fc003cc00fcc00cc0030c00c000f3c33830cecc33830023cfc7f3f10c03bf0ce
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1311t⟩
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tl.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tr.values = true := by
  decide +kernel
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 3149765557
noncomputable def c1312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0f100c003c00c4c02
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1312t⟩
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  decide +kernel
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 3149765577
noncomputable def c1313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf020cc40f1300833c00c033000f0031
noncomputable def c1313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc0cf03c30f0033308c0e3c38c03
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1313t⟩
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tl.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tr.values = true := by
  decide +kernel
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 3149765597
noncomputable def c1314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038c023c08cc200c433100c003c0cf00f1
noncomputable def c1314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c0c0c3c30c303000f003300f303
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1314t⟩
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tl.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tr.values = true := by
  decide +kernel
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 3149973217
noncomputable def c1315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c00d00c003103c4c02
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1315t⟩
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  decide +kernel
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 3150053217
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc433f1ccfc4c3f100fc703f1f0fc400f1000c70031303c00030003c300f0f03c300f1
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00fc003cc00fcc00cc0030c00c000f3c33830cecc3383002000f7003d0c03bf0ce
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 3150621217
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c340c31003c4030d3cfc0fff0000c0f0303c3c00031
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c038c0030c00c33320cf343fcd0c0c83f32
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 3150629217
noncomputable def c1318tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03c3c0fcf03cfc0f330000c0f0303f0c0ff30
noncomputable def c1318tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33320ff3430320f0c83ccd030c400f10c33433cd
noncomputable def c1318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1318tll c1318tlr
noncomputable def c1318trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc033000c30030300c0f0e0c0383c0e00c380003
noncomputable def c1318trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0330c03c303f0ccf0300c0cc30303c0c00c3
noncomputable def c1318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c1318trl c1318trr
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1318t⟩
theorem c1318tll_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tll.values = true := by
  decide +kernel
theorem c1318tlr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tlr.values = true := by
  decide +kernel
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1318tll c1318tlr (by decide +kernel) c1318tll_closed c1318tlr_closed
theorem c1318trl_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318trl.values = true := by
  decide +kernel
theorem c1318trr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318trr.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c1318trl c1318trr (by decide +kernel) c1318trl_closed c1318trr_closed
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 3150637217
noncomputable def c1319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3cc0ec00cc0303c4ccd00c3c3000c4c32
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1319t⟩
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  decide +kernel
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 3150701217
noncomputable def c1320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff40fdffc403d33f73f1c3c43f1c0c4030f0c003103c4ff1
noncomputable def c1320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3fc0fc33f00ff00c00f303f0033f3bfce333bffd30c8c0ef338c03
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1320t⟩
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tl.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tr.values = true := by
  decide +kernel
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 3150717217
noncomputable def c1321tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c4fff0000c4ff30000c0f0303f0c0f3f0
noncomputable def c1321tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c80ffd0fff43cfd003f430fd033f403fd
noncomputable def c1321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1321tll c1321tlr
noncomputable def c1321tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c000f00f3c03c303c0ccf0303f0ccc030c00c0c030000c3f320c0383c0e3000c3c03
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1321t⟩
theorem c1321tll_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tll.values = true := by
  decide +kernel
theorem c1321tlr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tlr.values = true := by
  decide +kernel
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1321tll c1321tlr (by decide +kernel) c1321tll_closed c1321tlr_closed
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tr.values = true := by
  decide +kernel
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 3151365337
noncomputable def c1322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f130c8f320f3003100c03300330331
noncomputable def c1322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c0f0c3cf0cc033038f0ec00f303
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1322t⟩
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tl.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tr.values = true := by
  decide +kernel
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 3151365357
noncomputable def c1323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03003cc0e33c8ff2c00c33103c43cc00c00cc00c4c32
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1323t⟩
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  decide +kernel
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 3151365377
noncomputable def c1324tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x33e3281001c006d991127001b6640000000ca04b546d9fec8000000006000006d9f1800151b67fb22b546d9fec8
noncomputable def c1324tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ed9f40e001c001b3651270006cd9000a0001038a89001b5b1016acff6a84b5ab3fdaa1ad6acff6a86a89001b5b1
noncomputable def c1324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 725605025) c1324tll c1324tlr
noncomputable def c1324trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x540000303016bb67d1d8b5aed9f476ad6bb67d1daa89036cfba93b20003668000036cfba2a240db3ee9125800086e
noncomputable def c1324trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad500db25fc054036c97f2d500db25fea8900d672f00000359c5c0028006b232a240359cbd1258006b43
noncomputable def c1324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523293287171) c1324trl c1324trr
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63484988826) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x6d9f00360db00030000), (unpackWindows 13 3 5 0x56b52d6a02d6a891512449c0039125d6a82d5002a00028000), c1324t⟩
theorem c1324tll_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tll.values = true := by
  decide +kernel
theorem c1324tlr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tlr.values = true := by
  decide +kernel
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 725605025) c1324tll c1324tlr (by decide +kernel) c1324tll_closed c1324tlr_closed
theorem c1324trl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trl.values = true := by
  decide +kernel
theorem c1324trr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trr.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523293287171) c1324trl c1324trr (by decide +kernel) c1324trl_closed c1324trr_closed
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63484988826) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 3151365397
noncomputable def c1325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8c323cc8cf200c433100c00cc0f300f1
noncomputable def c1325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf03c30f3c3300c3033c38003c00f303
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1325t⟩
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tl.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tr.values = true := by
  decide +kernel
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 3151365557
noncomputable def c1326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f100c703100c00fcc3f00f1
noncomputable def c1326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0fc00cc033038ccef33bc03
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1326t⟩
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tl.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tr.values = true := by
  decide +kernel
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 3151365597
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff23038c323cc8cf200c433100c00fc0ff00f1
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c30f0f3c30c0f303000f003300cf03
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 3151573217
noncomputable def c1328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c83cd30c8f320cc40f100c033000c40cd
noncomputable def c1328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c0f0c3cf0cc033038f0ec00f303
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1328t⟩
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tl.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tr.values = true := by
  decide +kernel
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 3151653217
noncomputable def c1329tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7c3f0000c7003100fc303f0000c0c0f0f03c0c3f0
noncomputable def c1329tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc4cff1f3fc43ff1fcfc40ff10cfc733f13cfc70ff1
noncomputable def c1329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1329tll c1329tlr
noncomputable def c1329trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf38f0cefc33833cec03f43032fffc7003d003f4300e
noncomputable def c1329trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033cc00ff003cc0cfcc00c000ffcf38c0030c00f000f
noncomputable def c1329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1329trl c1329trr
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1329t⟩
theorem c1329tll_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329tll.values = true := by
  decide +kernel
theorem c1329tlr_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329tlr.values = true := by
  decide +kernel
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1329tll c1329tlr (by decide +kernel) c1329tll_closed c1329tlr_closed
theorem c1329trl_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329trl.values = true := by
  decide +kernel
theorem c1329trr_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329trr.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1329trl c1329trr (by decide +kernel) c1329trl_closed c1329trr_closed
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 3151893217
noncomputable def c1330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f003300c00f0034c3200c003103c4c0e
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1330t⟩
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  decide +kernel
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 3151973217
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc403d0fc73f13fc703103c70f000c00f000c70f1
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfc03cc0ff03cc03f00fcce3038ccec00c00f
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 4429765217
noncomputable def c1332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfc00cc03000803003c4c0e
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1332t⟩
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  decide +kernel
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 4429973217
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0ec00cc03003400200c003103c4c02
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 4430053217
noncomputable def c1334tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1c8c9a0b9a0721c682e6832871a0b9a02a32682e6800029a0b9a0000000006000001a0b1800000b9ac600a871a0b9a0
noncomputable def c1334tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x41632817232b9ae68328cae6b9a00000000ca072872e6b9a0000ab9ae680a872e6b9a0721cb9ae680a8cae6b9a0
noncomputable def c1334tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3473716328864) c1334tlll c1334tllr
noncomputable def c1334tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11944173cb9465003432e40544173cb9439105cf2e405400d0cb9000105cd6540004d735950000035b2c50e400d0cb9
noncomputable def c1334tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x439105cd79519400d05e5015105cd79405400d05e5439135cf2e51944d73cb9000003417950e400d05e5
noncomputable def c1334tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22629792953) c1334tlrl c1334tlrr
noncomputable def c1334tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81146497) c1334tll c1334tlr
noncomputable def c1334trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32870006842000ab9ad038a870006842721c001a108002800040e015135cd7950e44d735e5465135cd7940029a0b40e
noncomputable def c1334trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa872e6b44e2a32682d139c8c9a0b44eca32682d139c871a0b44e7232001a10b28c80068422a1c682d13b2871a0b44e
noncomputable def c1334trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724909975618) c1334trll c1334trlr
noncomputable def c1334trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28006a230032001a16805400003030000035185f28cae6b44eca1cb9ad138a8cae6b44e7232b9ad1380060006b52
noncomputable def c1334trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x465135cdcbc0544d7372f439135cdcbd0e4417372f43900341cbd19400d072f015105cdcbd194417372f
noncomputable def c1334trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22549432111) c1334trrl c1334trrr
noncomputable def c1334tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1960432809038) c1334trl c1334trr
noncomputable def c1334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208028181989) c1334tl c1334tr
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x135ce0b980d05cd6682c0030000), (unpackWindows 11 3 5 0x19465c8c9519ca1ce438a872328439002a00028000), c1334t⟩
theorem c1334tlll_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334tlll.values = true := by
  decide +kernel
theorem c1334tllr_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334tllr.values = true := by
  decide +kernel
theorem c1334tll_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3473716328864) c1334tlll c1334tllr (by decide +kernel) c1334tlll_closed c1334tllr_closed
theorem c1334tlrl_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334tlrl.values = true := by
  decide +kernel
theorem c1334tlrr_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334tlrr.values = true := by
  decide +kernel
theorem c1334tlr_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22629792953) c1334tlrl c1334tlrr (by decide +kernel) c1334tlrl_closed c1334tlrr_closed
theorem c1334tl_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81146497) c1334tll c1334tlr (by decide +kernel) c1334tll_closed c1334tlr_closed
theorem c1334trll_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334trll.values = true := by
  decide +kernel
theorem c1334trlr_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334trlr.values = true := by
  decide +kernel
theorem c1334trl_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724909975618) c1334trll c1334trlr (by decide +kernel) c1334trll_closed c1334trlr_closed
theorem c1334trrl_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334trrl.values = true := by
  decide +kernel
theorem c1334trrr_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334trrr.values = true := by
  decide +kernel
theorem c1334trr_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22549432111) c1334trrl c1334trrr (by decide +kernel) c1334trrl_closed c1334trrr_closed
theorem c1334tr_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1960432809038) c1334trl c1334trr (by decide +kernel) c1334trl_closed c1334trr_closed
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208028181989) c1334tl c1334tr (by decide +kernel) c1334tl_closed c1334tr_closed
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 4430613217
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80f103343cd3cc0cf000c0c300cc0ff0
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c0f0c3cf0cc033038f0ec00f303
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 4430629217
noncomputable def c1336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03003cc0e00c8332c00c0f10334cf000c0c303fc03cd
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1336t⟩
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  decide +kernel
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 4430637217
noncomputable def c1337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80cd0f3403233c0ff000c0c303cc00f1
noncomputable def c1337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf03c30f3c3300c3033c38003c00f303
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1337t⟩
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tl.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tr.values = true := by
  decide +kernel
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 4430693217
noncomputable def c1338tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x14004df540aadad09e80000000ca040004df9281000109bf2a00aa80d09e8000000006000aa8000998000009bf2a00aa9ad09e8
noncomputable def c1338tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa09bd198a8600d044e2a186b41138a865ad044e0014686ab080055a1aac20015684df54002800040e0014001ab08a86000044e
noncomputable def c1338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1369520085) c1338tll c1338tlr
noncomputable def c1338trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa686a08ca8600d68232a186b5a08ca865ad682300010d4145c002800682301500000c0d0c400003030000034145ca860006823
noncomputable def c1338trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x43116b5ad0d0c40006b434310035ad0d0c41ad6b430150004d8fc0541a1363f015003434cc0541ad0d3301516b434cc0545a1363f
noncomputable def c1338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 765569059) c1338trl c1338trr
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740750438) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x16868d0d5ad635ac035ad099a1300276b40d6800d084de09bc0030000), (unpackWindows 5 3 5 0x150c001402a00028000), c1338t⟩
theorem c1338tll_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tll.values = true := by
  decide +kernel
theorem c1338tlr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tlr.values = true := by
  decide +kernel
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1369520085) c1338tll c1338tlr (by decide +kernel) c1338tll_closed c1338tlr_closed
theorem c1338trl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338trl.values = true := by
  decide +kernel
theorem c1338trr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338trr.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 765569059) c1338trl c1338trr (by decide +kernel) c1338trl_closed c1338trr_closed
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740750438) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 4430701217
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd00c8ff1ffc40fdc3c43f100c0c3003c73f1
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0fc00cc033038ccef33bc03
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 4430717217
noncomputable def c1340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33230380fd0ff403233c0ff000c0c303cc00f1
noncomputable def c1340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c30f0f3c30c0f303000f003300cf03
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1340t⟩
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tl.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tr.values = true := by
  decide +kernel
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 4431365217
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc833f13cfc7f3f1f03c000f1000c000f0303c003f1
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00f0c00c000f3003ff0ce0c03830ce3c338c003
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 8268805217
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x300c00f303803003c7003
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 9549013217
noncomputable def c1343t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f3c00c000ff000cf00e3000c30030c00830f1000340031000c0c030003c4300e
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1343t⟩
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343t.values = true := by
  decide +kernel
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 9549101217
noncomputable def c1344t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f3c00c000ff000cf00e3000c30030c00830f1000f40031000c0c030003c4300e
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1344t⟩
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344t.values = true := by
  decide +kernel
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 9549117217
noncomputable def c1345tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c400f10c3c4c330000c0c030330c00031
noncomputable def c1345tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0e3cc38f00e0c0083c020c0383c0e
noncomputable def c1345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1345tll c1345tlr
noncomputable def c1345trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f00fcc030f00c0c03f000c30033c00ccc03
noncomputable def c1345trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03c000f0c03c00c330c0fc3033cc0fc0c3
noncomputable def c1345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c1345trl c1345trr
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c1345t⟩
theorem c1345tll_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tll.values = true := by
  decide +kernel
theorem c1345tlr_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tlr.values = true := by
  decide +kernel
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1345tll c1345tlr (by decide +kernel) c1345tll_closed c1345tlr_closed
theorem c1345trl_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345trl.values = true := by
  decide +kernel
theorem c1345trr_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345trr.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c1345trl c1345trr (by decide +kernel) c1345trl_closed c1345trr_closed
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 9549125217
noncomputable def c1346tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc008f031fc0c400f1f00c43031000c00031300c73031
noncomputable def c1346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00fcc00c000f3003cc0033c00bf0020c0383003
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c1346t⟩
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tl.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tr.values = true := by
  decide +kernel
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 9549285217
noncomputable def c1347tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x2c000800f13c0c7f031c03c7c0310c0c70031000c00031300c73031
noncomputable def c1347tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ff003c000f0c00f3003c003ff0020c03b3002f000830023c008c003
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1347t⟩
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tl.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tr.values = true := by
  decide +kernel
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 9549445217
noncomputable def c1348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300cc0200c003103c4c0e
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1348t⟩
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  decide +kernel
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 9549765237
noncomputable def c1349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0f100c000c00c4c02
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1349t⟩
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  decide +kernel
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 9549765257
noncomputable def c1350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0f100c000c00c4c02
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1350t⟩
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  decide +kernel
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 9549765277
noncomputable def c1351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0ec00cc0303c400200c000c00c4c02
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1351t⟩
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  decide +kernel
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 9549765297
noncomputable def c1352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c003c00cc0303c4c0200c000c00c4c0e
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1352t⟩
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  decide +kernel
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 9549765337
noncomputable def c1353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0f100c000c00c4c02
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1353t⟩
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  decide +kernel
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 9549765357
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0f100c000c00c4c02
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 9549765377
noncomputable def c1355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0ec00cc0303c400200c000c00c4c02
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1355t⟩
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  decide +kernel
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 9549765397
noncomputable def c1356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c003c00cc0303c4c0200c000c00c4c0e
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1356t⟩
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  decide +kernel
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 9549765457
noncomputable def c1357tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c400310c0c4f03c000c0003c0c0f3f03c
noncomputable def c1357tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc0030c00ff002003c430023c008300e
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1357t⟩
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357tl.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357tr.values = true := by
  decide +kernel
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 9549765477
noncomputable def c1358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0f100c003c00c4c02
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1358t⟩
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  decide +kernel
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 9549765497
noncomputable def c1359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0f100c003c00c4c02
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1359t⟩
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  decide +kernel
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 9549765537
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0bc023c083f13cc40f130080313cf00fc00f003003c03f030f0c31
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c00fc30f3c3c03f303c00cc03333bfc23038f0e3f38f03
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 9549765557
noncomputable def c1361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0f100c003c00c4c02
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1361t⟩
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  decide +kernel
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 9549765577
noncomputable def c1362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf03c30cc033c3b003cc0c0c23008f0200c40300cc003c03c4c0e
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1362t⟩
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  decide +kernel
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 9549765597
noncomputable def c1363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c38f0230380f100c003c00c4c02
noncomputable def c1363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c3c30f303c00cc030c0cf03
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1363t⟩
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  decide +kernel
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 9549973217
noncomputable def c1364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c00d00c003103c4c02
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1364t⟩
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  decide +kernel
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 9550085217
noncomputable def c1365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c003c00cc03300800e00c003103c4c0e
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1365t⟩
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  decide +kernel
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 9550245217
noncomputable def c1366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300cc0200c003103c4c0e
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1366t⟩
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  decide +kernel
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 9550621217
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf03c30f3c3c00cc033cc8c0e3c3b303
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 9550629217
noncomputable def c1368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc8c0e3334fcd30cbff000c7f3000c3c30f3c00f1
noncomputable def c1368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0c00f030f0c30f0c303cc0f0033c38003300cf03
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1368t⟩
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tl.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tr.values = true := by
  decide +kernel
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 9550637217
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80f13334fcdf3c3ff000c3c30fcc0031
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0c3cf0c00f300f3033038f0ec00cf03
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 9550725217
noncomputable def c1370t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30030003ff0320c038c003fc0c400f1000c000313c0c43032
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1370t⟩
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370t.values = true := by
  decide +kernel
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 9550885217
noncomputable def c1371t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c300e3000c30030c0c8f032000c00031003c7f032
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1371t⟩
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 2) c1371t.values = true := by
  decide +kernel
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 9551093217
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303f003300fc030034c3200c003103c4c0e
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 9551365237
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0ec00cc0300c40f100c000c0330c32
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 9551365277
noncomputable def c1374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003cc0e000f00303c4c3200c00cc00c400e
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1374t⟩
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  decide +kernel
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 9551365297
noncomputable def c1375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0f100c00cc00c4c32
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1375t⟩
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  decide +kernel
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 9551365337
noncomputable def c1376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c0f0c3300cf0ec00f3033cc80f130c80cc00c033000c4c0e
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1376t⟩
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  decide +kernel
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 9551365357
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03003cc0e33c8ff2c00c33103c43cc00c00cc00c4c32
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 9551365377
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc8c0e0cc8c32f0c8f3203c403130c40cc00c00f033303f1
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fcc3f0c33c0c0c3003cc030c0c0033c38ccec00f303
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 9551365397
noncomputable def c1379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf03c30c303c00cc03cc0cf0e3cc8c0e03c4030033003130c8003
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1379t⟩
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  decide +kernel
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 9551365477
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0f100c00fc00c4c32
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 9551365537
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4c3230c4f3103c43fc3ff00fc00c03f033f0031
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3cc03003f00f3338fcef3cbff2303b003
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 9551365577
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf230cbc3203c43313cc43f100c43fc3ff00fc00c03f033f0c31
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfc03cc03003c0cf3f38cce0f3bff20fc8ff2303b003
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 9551365597
noncomputable def c1383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc8c0e3c380f100c00fc00c4c32
noncomputable def c1383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3cf0cf03300c303cc0f0c3
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1383t⟩
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tl.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tr.values = true := by
  decide +kernel
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 9551573217
noncomputable def c1384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c0f0c3300cf0ec00f3033cc80cd30c803100c033003c4c0e
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1384t⟩
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  decide +kernel
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 9551685217
noncomputable def c1385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf033b003300cc3200c003103c4c0e
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1385t⟩
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  decide +kernel
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 9551845217
noncomputable def c1386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cc03303b003003cc3233c833100c003103c4ff2
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1386t⟩
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  decide +kernel
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 10829765217
noncomputable def c1387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfc00cc03000803003c4c0e
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1387t⟩
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  decide +kernel
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 10829973217
noncomputable def c1388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0ec00cc03003400200c003103c4c02
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1388t⟩
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  decide +kernel
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 10830053217
noncomputable def c1389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00fc00cc0e3338c0300083f100f403100c00f003c4c02
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1389t⟩
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  decide +kernel
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 10830613217
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c0f0c3300cf0ec00f30300c80f1033433000c0c303cc0c0e
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 10831365237
noncomputable def c1391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00fc00cc0e3338c0300c80f10fc400c00c00f00330c32
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1391t⟩
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  decide +kernel
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 10831365277
noncomputable def c1392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300c00f000cc0e333b00330c83f100c80cc00c00f003c400e
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1392t⟩
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  decide +kernel
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 10831365297
noncomputable def c1393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03f0033038cce300c3f100c80cc00c00f003c4c32
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1393t⟩
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  decide +kernel
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 10831365337
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0fc403230c80cc00c033003c00f1
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330fc30c00fc03f303333b003300cf03
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 10831365357
noncomputable def c1395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff23038f3200c8c3233c833103c40cc00c00f00f303f1
noncomputable def c1395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00fcf0c00fcc3f3033c0f0033338fce300f0c3
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1395t⟩
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tl.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tr.values = true := by
  decide +kernel
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 10831365377
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e00c8c320cc80f100c00f003303f1
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330fc30c00fc03f303333b003300cf03
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 10831365397
noncomputable def c1397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338c323038f0e03c43f100c00f00330032
noncomputable def c1397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330fc30c00fc03f303c00cc030c0cf03
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1397t⟩
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  decide +kernel
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 10831365477
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03f0033038cce300c3f100c80fc00c00f003c4c32
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 10831365497
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c00fc03f0033338003300c00e00c8c3203c403003c00fc0fc4c0e
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 10831365537
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38cce30c8f3230380f10fc43f000c00f003f0032
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3c00fc03f30f3c0f0c3c00cc03cc0f3c3
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 10831365557
noncomputable def c1401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03f0033038cce300c3f100c80fc00c00f003c4c32
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1401t⟩
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  decide +kernel
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 10831365577
noncomputable def c1402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e30c8f320fc80f10fc43f000c00f003f0032
noncomputable def c1402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf003f00fcc3cf03c30cc033f3b003cc0f3c3
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1402t⟩
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tl.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tr.values = true := by
  decide +kernel
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 10831365597
noncomputable def c1403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce000cf0e3cc8c0e33383f100c80fc00c00f003c4c32
noncomputable def c1403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf003f00fcc3f0c30f0f303300c3033c0f3c3
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1403t⟩
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  decide +kernel
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 10831525217
noncomputable def c1404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfc00cc0300c803003c4c0e
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1404t⟩
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  decide +kernel
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 14668853217
noncomputable def c1405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03fcc0f003300cf0330380f1033433000c0c303cc0f0e
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1405t⟩
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  decide +kernel
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 14669181217
noncomputable def c1406tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331ccc703130c7c313cc3f3000c0c30f0c0031
noncomputable def c1406tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dfc37c0d0c3730d003700dfcc40f1c3c4c0d
noncomputable def c1406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1406tll c1406tlr
noncomputable def c1406trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e3c3bf02330bcc2300bc02c334ccdf334f02
noncomputable def c1406trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03fc0fcc3f3c0ff03300fc03cc0f0c3
noncomputable def c1406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1406trl c1406trr
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1406t⟩
theorem c1406tll_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tll.values = true := by
  decide +kernel
theorem c1406tlr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tlr.values = true := by
  decide +kernel
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1406tll c1406tlr (by decide +kernel) c1406tll_closed c1406tlr_closed
theorem c1406trl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406trl.values = true := by
  decide +kernel
theorem c1406trr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406trr.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1406trl c1406trr (by decide +kernel) c1406trl_closed c1406trr_closed
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 14669341217
noncomputable def c1407tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc40f1ccc7c310cc4f31c0c7f3000c7c3000c0c303cc0c31
noncomputable def c1407tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xb00233340cdc337ccd3c3430dcc34c0d003700df037f0d
noncomputable def c1407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1407tll c1407tlr
noncomputable def c1407trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3b30ec03bcc20038c0ec30bf02030b302f0083023c08cc2
noncomputable def c1407trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f00fc0c3c30f03f3c0c303cc0cc03000f003f00ff03
noncomputable def c1407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1407trl c1407trr
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1407t⟩
theorem c1407tll_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tll.values = true := by
  decide +kernel
theorem c1407tlr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tlr.values = true := by
  decide +kernel
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1407tll c1407tlr (by decide +kernel) c1407tll_closed c1407tlr_closed
theorem c1407trl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407trl.values = true := by
  decide +kernel
theorem c1407trr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407trr.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1407trl c1407trr (by decide +kernel) c1407trl_closed c1407trr_closed
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 14669501217
noncomputable def c1408tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30337f331003c400cd00cc43331000c03030cc0c0f331
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f0c00c003f300fc300e0c308f0c2fc308c003
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1408t⟩
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408tl.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 14670781217
noncomputable def c1409tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7c310cc7f313cc3f3000c0c30f0c0031
noncomputable def c1409tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdfc340cd333430d0034c0df034f0d
noncomputable def c1409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1409tll c1409tlr
noncomputable def c1409trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0e303bc0e3c38cf2f0c8f32fccbcf2
noncomputable def c1409trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc30c03f30fcf03300fc03cc0ff03
noncomputable def c1409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1409trl c1409trr
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1409t⟩
theorem c1409tll_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tll.values = true := by
  decide +kernel
theorem c1409tlr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tlr.values = true := by
  decide +kernel
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1409tll c1409tlr (by decide +kernel) c1409tll_closed c1409tlr_closed
theorem c1409trl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409trl.values = true := by
  decide +kernel
theorem c1409trr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409trr.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1409trl c1409trr (by decide +kernel) c1409trl_closed c1409trr_closed
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 14670941217
noncomputable def c1410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00c433103c4f3000c0c30f0c3f30
noncomputable def c1410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccdf337f0df03430d3c340cd
noncomputable def c1410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1410tll c1410tlr
noncomputable def c1410trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f038f0efc3bcf23ccbf3233c8c0e
noncomputable def c1410trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fff03f00f3033c0f0c3
noncomputable def c1410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1410trl c1410trr
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1410t⟩
theorem c1410tll_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tll.values = true := by
  decide +kernel
theorem c1410tlr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tlr.values = true := by
  decide +kernel
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1410tll c1410tlr (by decide +kernel) c1410tll_closed c1410tlr_closed
theorem c1410trl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410trl.values = true := by
  decide +kernel
theorem c1410trr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410trr.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1410trl c1410trr (by decide +kernel) c1410trl_closed c1410trr_closed
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 14671101217
noncomputable def c1411tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc0fc30ff0c3f030000c030303c0c03c30
noncomputable def c1411tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3fcf03cfc3f0f03fcc3ff303c3c0fcf0
noncomputable def c1411tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c1411tlll c1411tllr
noncomputable def c1411tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf343ccd3f33430cd0fc3400cd3c334330d03034030d00cc7fff0000c40c31003c40f0d
noncomputable def c1411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1411tll c1411tlr
noncomputable def c1411trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f00ccc030f00c30030f038c0033c00c3cf20fcc830f20f0c83fcd3ff3430320ccc8300e
noncomputable def c1411trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcfcf33f0fcfcfc3f3c0fc3c3f0ccfc003f3cf0cffc33c30cf30333c0cff033f30c303f
noncomputable def c1411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49923) c1411trl c1411trr
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1411t⟩
theorem c1411tlll_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tlll.values = true := by
  decide +kernel
theorem c1411tllr_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tllr.values = true := by
  decide +kernel
theorem c1411tll_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c1411tlll c1411tllr (by decide +kernel) c1411tlll_closed c1411tllr_closed
theorem c1411tlr_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tlr.values = true := by
  decide +kernel
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1411tll c1411tlr (by decide +kernel) c1411tll_closed c1411tlr_closed
theorem c1411trl_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411trl.values = true := by
  decide +kernel
theorem c1411trr_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411trr.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49923) c1411trl c1411trr (by decide +kernel) c1411trl_closed c1411trr_closed
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 14669029217
noncomputable def c1412tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcd30334f3f100fc433f1fcfc4c0f0f03c33030000c03030003c000f1
noncomputable def c1412tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03ff00fc3003fc338c003000fc300e0c338f30200c083302fcc08f0ce
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1412t⟩
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412tl.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412tr.values = true := by
  decide +kernel
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 14669189217
noncomputable def c1413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c0cd00c0c3003c4302
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1413t⟩
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  decide +kernel
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 14669349217
noncomputable def c1414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f3038003c00c30203080f100c0c30033400e
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1414t⟩
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  decide +kernel
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 14669829217
noncomputable def c1415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03fcc0f003300cf0330380cd0c08f3000c0c3003c4f0e
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1415t⟩
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  decide +kernel
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 14670789217
noncomputable def c1416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03830e0cc8ccdf334c0e33c7f3003c7c3000c0c303cc00cd
noncomputable def c1416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3fc30ff03030c03fcc0fc030c0f003fc38003300cf03
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1416t⟩
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tl.values = true := by
  decide +kernel
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tr.values = true := by
  decide +kernel
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 14670949217
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03830e33cbccd0cc8c0e0337f3003c7c3000c0c303cc0ccd
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3fc30ff03030c03fcc0fc030c0f003fc38003300cf03
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 14671589217
noncomputable def c1418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03fcc0f003300cf0330380cd0cc8f3000c0c3003c4f0e
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1418t⟩
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  decide +kernel
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 14671749217
noncomputable def c1419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc833203c80f100c0c303cc00cd
noncomputable def c1419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0c3cf0f3033c3b003300cf03
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1419t⟩
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tl.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tr.values = true := by
  decide +kernel
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 14671909217
noncomputable def c1420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3833230380f100c0c303cc00cd
noncomputable def c1420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f303c00cc030c0cf03
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1420t⟩
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tl.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tr.values = true := by
  decide +kernel
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 14668933357
noncomputable def c1421tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c0c00fc00ff0cc03030f0000c030300f0c03cf0
noncomputable def c1421tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3d003c40ff1300f733cccfc3330cccf3333fcc
noncomputable def c1421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c1421tll c1421tlr
noncomputable def c1421trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30030cf383fce3000c300e33cf400fd00ff43c0e
noncomputable def c1421trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcccff30ffc003f0f00cc30333c0cc0ff
noncomputable def c1421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52227) c1421trl c1421trr
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1421t⟩
theorem c1421tll_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tll.values = true := by
  decide +kernel
theorem c1421tlr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tlr.values = true := by
  decide +kernel
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c1421tll c1421tlr (by decide +kernel) c1421tll_closed c1421tlr_closed
theorem c1421trl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trl.values = true := by
  decide +kernel
theorem c1421trr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trr.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52227) c1421trl c1421trr (by decide +kernel) c1421trl_closed c1421trr_closed
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 14668933377
noncomputable def c1422t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff0c00c003fc000c300e0cf38c003003f400f103fc403f0000c03030cc030c00e
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1422t⟩
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422t.values = true := by
  decide +kernel
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
