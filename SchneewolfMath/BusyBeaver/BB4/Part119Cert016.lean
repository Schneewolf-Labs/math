import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c1292M : Machine 4 := unpackMachine4 7788161397
noncomputable def c1292tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333c0c0330ccc0fc000c00c033003c0c0c
noncomputable def c1292tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8f32fcc8cf20f04c323f33fcc0307c32
noncomputable def c1292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1292tll c1292tlr
noncomputable def c1292trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbf3e03f8cfef0f833effc803e30f8f3e
noncomputable def c1292trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f0c0c00f3ffbffe000cc0f
noncomputable def c1292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1292trl c1292trr
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1292t⟩
theorem c1292tll_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tll.values = true := by
  decide +kernel
theorem c1292tlr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tlr.values = true := by
  decide +kernel
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1292tll c1292tlr (by decide +kernel) c1292tll_closed c1292tlr_closed
theorem c1292trl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292trl.values = true := by
  decide +kernel
theorem c1292trr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292trr.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1292trl c1292trr (by decide +kernel) c1292trl_closed c1292trr_closed
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 9068161397
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03200cc803c10300400c10c0c830cc0cf300cf0000c000f0003303fcc
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c0cfe0fcf800fe00c0c003e0c0f8f3f23c3c8fcf23ffc8333e
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 10348161397
noncomputable def c1294tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00c00f00fc0ccc
noncomputable def c1294tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233cbc320f0403230c8f32
noncomputable def c1294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1294tll c1294tlr
noncomputable def c1294trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1294trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fffef3f83fe3ff8303
noncomputable def c1294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1294trl c1294trr
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1294t⟩
theorem c1294tll_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tll.values = true := by
  decide +kernel
theorem c1294tlr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tlr.values = true := by
  decide +kernel
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1294tll c1294tlr (by decide +kernel) c1294tll_closed c1294tlr_closed
theorem c1294trl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294trl.values = true := by
  decide +kernel
theorem c1294trr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294trr.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1294trl c1294trr (by decide +kernel) c1294trl_closed c1294trr_closed
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 15468161397
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc1c304cc10f070cc33330f000c00f003300c1
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfc303cc0cf0330f80fef0c803ec0fb0fe
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 20588161397
noncomputable def c1296tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f33ccc0f300cc00c00f00fc0ccc
noncomputable def c1296tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233cbc3203043c130c8f32
noncomputable def c1296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1296tll c1296tlr
noncomputable def c1296trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1296trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffffef3f83fe3ff8303
noncomputable def c1296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1296trl c1296trr
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1296t⟩
theorem c1296tll_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tll.values = true := by
  decide +kernel
theorem c1296tlr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tlr.values = true := by
  decide +kernel
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1296tll c1296tlr (by decide +kernel) c1296tll_closed c1296tlr_closed
theorem c1296trl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296trl.values = true := by
  decide +kernel
theorem c1296trr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296trr.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1296trl c1296trr (by decide +kernel) c1296trl_closed c1296trr_closed
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 23148161397
noncomputable def c1297tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00c00f00fc0ccc
noncomputable def c1297tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c80f233c8f320f04c32f0cbf32
noncomputable def c1297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1297tll c1297tlr
noncomputable def c1297trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1297trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffffef3f83fe3ff8303
noncomputable def c1297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1297trl c1297trr
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1297t⟩
theorem c1297tll_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tll.values = true := by
  decide +kernel
theorem c1297tlr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tlr.values = true := by
  decide +kernel
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1297tll c1297tlr (by decide +kernel) c1297tll_closed c1297tlr_closed
theorem c1297trl_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297trl.values = true := by
  decide +kernel
theorem c1297trr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297trr.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1297trl c1297trr (by decide +kernel) c1297trl_closed c1297trr_closed
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 172161397
noncomputable def c1298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf830303040300330c32
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1298t⟩
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  decide +kernel
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 1516161397
noncomputable def c1299tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc330f0cc0033300cc0c33003f0c0fc300f0000c000f0303c0c3f0
noncomputable def c1299tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc1cff040fc1c3f04cfc130f0433c1c030403c1c0f0733c1
noncomputable def c1299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1299tll c1299tlr
noncomputable def c1299trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f830fe3c0f800fec03f8003e0c0f800f23c0cbf032c03cb303e
noncomputable def c1299trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3c030fc0c3cc30f00c0f030300ffb03fe30ff8c303
noncomputable def c1299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c1299trl c1299trr
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1299t⟩
theorem c1299tll_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tll.values = true := by
  decide +kernel
theorem c1299tlr_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tlr.values = true := by
  decide +kernel
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1299tll c1299tlr (by decide +kernel) c1299tll_closed c1299tlr_closed
theorem c1299trl_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299trl.values = true := by
  decide +kernel
theorem c1299trr_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299trr.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c1299trl c1299trr (by decide +kernel) c1299trl_closed c1299trr_closed
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 2796161397
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c83fc1cff070fc1303040fc133f0400c1c0330f0cc30fc0003000fc303f00033300c1
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330f30c0c330f00c0f03fe30ffb0303cc3f8f03e0c3f8003e003cb00f2c00f803fe
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 5356161397
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0cb3fc10c0c8cfc103f070fc10ff0400c1c0330f0cc30fc0003000fc303f00033300c1
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330f3030c330fc0c0cc3fe00c0cc30300ff830fecc3fb003ec03c8003e3c0fb03fe
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 7916161397
noncomputable def c1302tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3f300cc3333ccc0030c0c00c00f00fc3c0c
noncomputable def c1302tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8f32fcc80f230cbc3203043c100c8332
noncomputable def c1302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1302tll c1302tlr
noncomputable def c1302trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3f8f3efcf80fe30fbc3e3fcbff200f833e
noncomputable def c1302trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f0c0c00f3ffbffe000cc0f
noncomputable def c1302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1302trl c1302trr
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1302t⟩
theorem c1302tll_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tll.values = true := by
  decide +kernel
theorem c1302tlr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tlr.values = true := by
  decide +kernel
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1302tll c1302tlr (by decide +kernel) c1302tll_closed c1302tlr_closed
theorem c1302trl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302trl.values = true := by
  decide +kernel
theorem c1302trr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302trr.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1302trl c1302trr (by decide +kernel) c1302trl_closed c1302trr_closed
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 10476161397
noncomputable def c1303tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00c00f00fc0ccc
noncomputable def c1303tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2fcc80f233cbc320f0403230c8f32
noncomputable def c1303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1303tll c1303tlr
noncomputable def c1303trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0cf8f3efcf8c3e3fcbff200fbc3e
noncomputable def c1303trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fffef3f83fe3ff8303
noncomputable def c1303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1303trl c1303trr
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1303t⟩
theorem c1303tll_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tll.values = true := by
  decide +kernel
theorem c1303tlr_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tlr.values = true := by
  decide +kernel
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1303tll c1303tlr (by decide +kernel) c1303tll_closed c1303tlr_closed
theorem c1303trl_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303trl.values = true := by
  decide +kernel
theorem c1303trr_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303trr.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1303trl c1303trr (by decide +kernel) c1303trl_closed c1303trr_closed
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 11756161397
noncomputable def c1304tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c1304tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f233cbcf20cc8f3200c8c32f0cbf32
noncomputable def c1304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1304tll c1304tlr
noncomputable def c1304trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbf3e03f8cfef0f833effc803e30f8f3e
noncomputable def c1304trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f0c0c00f3ffbffe000cc0f
noncomputable def c1304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1304trl c1304trr
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1304t⟩
theorem c1304tll_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tll.values = true := by
  decide +kernel
theorem c1304tlr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tlr.values = true := by
  decide +kernel
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1304tll c1304tlr (by decide +kernel) c1304tll_closed c1304tlr_closed
theorem c1304trl_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304trl.values = true := by
  decide +kernel
theorem c1304trr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304trr.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1304trl c1304trr (by decide +kernel) c1304trl_closed c1304trr_closed
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 16876161397
noncomputable def c1305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf203c8cf230c80c10f07c323f33ccc0f300cc00c03f03333fcc
noncomputable def c1305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ffff83fe3ff830333fbc3e03f803e3fcbff230fbcfe
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1305t⟩
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tl.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tr.values = true := by
  decide +kernel
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 20716161397
noncomputable def c1306tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00c00f00fc0ccc
noncomputable def c1306tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c80f233c8f320f04c32f0cbf32
noncomputable def c1306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1306tll c1306tlr
noncomputable def c1306trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0cf8f3efcf8c3e3fcbff200fbc3e
noncomputable def c1306trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffffef3f83fe3ff8303
noncomputable def c1306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1306trl c1306trr
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1306t⟩
theorem c1306tll_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tll.values = true := by
  decide +kernel
theorem c1306tlr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tlr.values = true := by
  decide +kernel
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1306tll c1306tlr (by decide +kernel) c1306tll_closed c1306tlr_closed
theorem c1306trl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306trl.values = true := by
  decide +kernel
theorem c1306trr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306trr.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1306trl c1306trr (by decide +kernel) c1306trl_closed c1306trr_closed
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 23276161397
noncomputable def c1307tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10f30fccff30ccc00c03f00333ccc
noncomputable def c1307tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3cbf3230cbc323cc80f2
noncomputable def c1307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1307tll c1307tlr
noncomputable def c1307trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1307trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffffef3f83fe3ff8303
noncomputable def c1307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1307trl c1307trr
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1307t⟩
theorem c1307tll_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tll.values = true := by
  decide +kernel
theorem c1307tlr_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tlr.values = true := by
  decide +kernel
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1307tll c1307tlr (by decide +kernel) c1307tll_closed c1307tlr_closed
theorem c1307trl_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307trl.values = true := by
  decide +kernel
theorem c1307trr_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307trr.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1307trl c1307trr (by decide +kernel) c1307trl_closed c1307trr_closed
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 24556161397
noncomputable def c1308tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c130c8fccff300c13333ccc00c03f003303cc
noncomputable def c1308tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ff2ffc803e33cbcf23ccbf3203c83f2
noncomputable def c1308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1308tll c1308tlr
noncomputable def c1308trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c1308trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0f0c33f3cfccff
noncomputable def c1308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1308trl c1308trr
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1308t⟩
theorem c1308tll_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tll.values = true := by
  decide +kernel
theorem c1308tlr_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tlr.values = true := by
  decide +kernel
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1308tll c1308tlr (by decide +kernel) c1308tll_closed c1308tlr_closed
theorem c1308trl_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308trl.values = true := by
  decide +kernel
theorem c1308trr_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308trr.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1308trl c1308trr (by decide +kernel) c1308trl_closed c1308trr_closed
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 2860161397
noncomputable def c1309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80c10f04ccc00c00f00330001
noncomputable def c1309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0c3003c0fef0c803e30f8303
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1309t⟩
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tl.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tr.values = true := by
  decide +kernel
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 7980161397
noncomputable def c1310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030cc3200c00cc030403e
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1310t⟩
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  decide +kernel
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 9260161397
noncomputable def c1311tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc8f03200cc800320030403c10c0c800010cf303fcc003300030003c00cf00c3300c01
noncomputable def c1311tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f0003c030f0030c0cfe00c0c0cc30fcf8303e0ccf8fff23f3c8f3f2000f800fe
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1311t⟩
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tl.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tr.values = true := by
  decide +kernel
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 10540161397
noncomputable def c1312tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04fccff300c13333ccc00c00f003303cc
noncomputable def c1312tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fc8f3230cbc320ccbf32
noncomputable def c1312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1312tll c1312tlr
noncomputable def c1312trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff8cfef3f83fe3cfbf3e30fbc3e0cf80fe
noncomputable def c1312trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c3ff0f033c00f0c0c0c30f0c30f
noncomputable def c1312tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1312trl c1312trr
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1312t⟩
theorem c1312tll_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tll.values = true := by
  decide +kernel
theorem c1312tlr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tlr.values = true := by
  decide +kernel
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1312tll c1312tlr (by decide +kernel) c1312tll_closed c1312tlr_closed
theorem c1312trl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312trl.values = true := by
  decide +kernel
theorem c1312trr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312trr.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1312trl c1312trr (by decide +kernel) c1312trl_closed c1312trr_closed
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 20780161397
noncomputable def c1313tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c1313tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef3c8ff2ffcbf3230cbc323cc8cf2
noncomputable def c1313tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1313tll c1313tlr
noncomputable def c1313trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe33fbcfe0ffbf3ef0f833e3cf80fe
noncomputable def c1313trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3cfff3f03fc03f0c0c0c30f0c33f
noncomputable def c1313tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1313trl c1313trr
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1313t⟩
theorem c1313tll_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tll.values = true := by
  decide +kernel
theorem c1313tlr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tlr.values = true := by
  decide +kernel
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1313tll c1313tlr (by decide +kernel) c1313tll_closed c1313tlr_closed
theorem c1313trl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313trl.values = true := by
  decide +kernel
theorem c1313trr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313trr.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1313trl c1313trr (by decide +kernel) c1313trl_closed c1313trr_closed
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 22060161397
noncomputable def c1314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030cc3200c00cc030403e
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1314t⟩
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  decide +kernel
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 23340161397
noncomputable def c1315tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04fccff300c13333ccc00c03f003303cc
noncomputable def c1315tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f3c83f23fc80f2f0c8f32fcc8cf2
noncomputable def c1315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1315tll c1315tlr
noncomputable def c1315trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff8cfef3f83fe3cfbf3e30fbc3e0cf80fe
noncomputable def c1315trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3cfff3f03fc03f0c0c0c30f0c33f
noncomputable def c1315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1315trl c1315trr
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1315t⟩
theorem c1315tll_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tll.values = true := by
  decide +kernel
theorem c1315tlr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tlr.values = true := by
  decide +kernel
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1315tll c1315tlr (by decide +kernel) c1315tll_closed c1315tlr_closed
theorem c1315trl_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315trl.values = true := by
  decide +kernel
theorem c1315trr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315trr.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1315trl c1315trr (by decide +kernel) c1315trl_closed c1315trr_closed
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 428161397
noncomputable def c1316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e0c0ccf23fc803e0304c3200c00cc0f30f32
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1316t⟩
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  decide +kernel
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 1772161397
noncomputable def c1317tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x35ab00075d0012c03b57409ab00075d0011203b693349b00075d04eac001d7413a48007a4cd692001e9300020007a24000000006000001e997902692001e9334998007a4c
noncomputable def c1317tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x876af564044800038226b403af5653ad00ebd59d6b403af5675a480ebd59013403af5649a480ebd5900014cbc8040001e902014e9203af56749d00ebd59
noncomputable def c1317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1317tll c1317tlr
noncomputable def c1317trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2692001e6d80021e994be4eb4001d2bb5ad00074ae013403b52bb499800099ed274001d2b93a4800099e4ce60000e08002000048ed69200026789ad00074ae
noncomputable def c1317trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4e9203d2d3f5a480f4b4fd6b403d2c9c0021db4b27269203d2d3f49d00f4b2726b403d2c9c00000f48132266001db4804480f49e6013403d2c9d3ad00f4b27
noncomputable def c1317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537873602) c1317trl c1317trr
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3614617633666) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1e9901e803b40038000), (unpackWindows 12 3 5 0xd6b49d689ad693a0135a4cf5a4a749269202240020000), c1317t⟩
theorem c1317tll_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317tll.values = true := by
  decide +kernel
theorem c1317tlr_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317tlr.values = true := by
  decide +kernel
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1317tll c1317tlr (by decide +kernel) c1317tll_closed c1317tlr_closed
theorem c1317trl_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317trl.values = true := by
  decide +kernel
theorem c1317trr_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317trr.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537873602) c1317trl c1317trr (by decide +kernel) c1317trl_closed c1317trr_closed
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3614617633666) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 3052161397
noncomputable def c1318tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10480edb548614001ed530aa8007b54011203b6d509850007b54000000006000001edb7900008001ec915850007b54
noncomputable def c1318tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x320126207b6dfc15881edb7f086207b6dfc21851edb7f000087b6dfc09851edb7f056147b6dfc00081edb7f0
noncomputable def c1318tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3368463293268) c1318tlll c1318tllr
noncomputable def c1318tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30ac5b6f841c4316dbe0a40005b6f84101316dbe1070ac5b6f82900007b488040005b6f81101316dbe0a410c5b6f829
noncomputable def c1318tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21851ed2e6100087b4b9849851ed2e6156147b4b98410c00ed559c4316dbe1070ac0007559013003b556710c00ed559
noncomputable def c1318tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72036579393) c1318tlrl c1318tlrr
noncomputable def c1318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95875585) c1318tll c1318tlr
noncomputable def c1318trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30aa8000a9e556a0000e08002000048e56140002a78044800038226207b4b9855881ed2e6186207b4b9870aa8000382
noncomputable def c1318trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30ae00f6dca86207b6d2f800200f6dca013803db7289881edb4be8614001ead80021edb4be00207b6d2f95881edb4be
noncomputable def c1318trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 654177237686) c1318trll c1318trlr
noncomputable def c1318trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x81db6c27c41203dabb800000f6913000876db09c04480f6aeec43803db72889a80076da826a001db6810480f6aee
noncomputable def c1318trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x218500f6c57c43003da4ac98500f6c57561403db15f0ac00f692b562076db09e1881db6c27013003da4ac10c00f692b
noncomputable def c1318trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 655013669927) c1318trrl c1318trrr
noncomputable def c1318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72478584266) c1318trl c1318trr
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2179804769) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1edb01ec03b40038000), (unpackWindows 17 3 5 0x62180431856004c61558620ac4098800108614ac289856209041202240020000), c1318t⟩
theorem c1318tlll_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tlll.values = true := by
  decide +kernel
theorem c1318tllr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tllr.values = true := by
  decide +kernel
theorem c1318tll_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3368463293268) c1318tlll c1318tllr (by decide +kernel) c1318tlll_closed c1318tllr_closed
theorem c1318tlrl_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tlrl.values = true := by
  decide +kernel
theorem c1318tlrr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tlrr.values = true := by
  decide +kernel
theorem c1318tlr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72036579393) c1318tlrl c1318tlrr (by decide +kernel) c1318tlrl_closed c1318tlrr_closed
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95875585) c1318tll c1318tlr (by decide +kernel) c1318tll_closed c1318tlr_closed
theorem c1318trll_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318trll.values = true := by
  decide +kernel
theorem c1318trlr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318trlr.values = true := by
  decide +kernel
theorem c1318trl_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 654177237686) c1318trll c1318trlr (by decide +kernel) c1318trll_closed c1318trlr_closed
theorem c1318trrl_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318trrl.values = true := by
  decide +kernel
theorem c1318trrr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318trrr.values = true := by
  decide +kernel
theorem c1318trr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 655013669927) c1318trrl c1318trrr (by decide +kernel) c1318trrl_closed c1318trrr_closed
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72478584266) c1318trl c1318trr (by decide +kernel) c1318trl_closed c1318trr_closed
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2179804769) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 8172161397
noncomputable def c1319tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff30cccf3303cc3033c0c00c00f000300cc
noncomputable def c1319tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8f32fcc8cf230cbc3203043c100c8332
noncomputable def c1319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1319tll c1319tlr
noncomputable def c1319trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbf3e03f8cfef0f833effc803e30f8f3e
noncomputable def c1319trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f0c0c00f3ffbffe000cc0f
noncomputable def c1319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1319trl c1319trr
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1319t⟩
theorem c1319tll_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tll.values = true := by
  decide +kernel
theorem c1319tlr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tlr.values = true := by
  decide +kernel
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1319tll c1319tlr (by decide +kernel) c1319tll_closed c1319tlr_closed
theorem c1319trl_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319trl.values = true := by
  decide +kernel
theorem c1319trr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319trr.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1319trl c1319trr (by decide +kernel) c1319trl_closed c1319trr_closed
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 9452161397
noncomputable def c1320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33203cc830320030403c13c0c833cc0ff3000cc000c00cf00c3300c01
noncomputable def c1320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0f0f003f80cfe00c0c303e0ccf8fff23f3c8f3f2000f83f3e
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1320t⟩
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tl.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tr.values = true := by
  decide +kernel
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 10732161397
noncomputable def c1321tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x10f30fccff30ccc00c00f00333ccc
noncomputable def c1321tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8f32fccbc320f0403230c8332
noncomputable def c1321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1321tll c1321tlr
noncomputable def c1321trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0cf8f3efcf8c3e3fcbff200fbc3e
noncomputable def c1321trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fffef3f83fe3ff8303
noncomputable def c1321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1321trl c1321trr
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1321t⟩
theorem c1321tll_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tll.values = true := by
  decide +kernel
theorem c1321tlr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tlr.values = true := by
  decide +kernel
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1321tll c1321tlr (by decide +kernel) c1321tll_closed c1321tlr_closed
theorem c1321trl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321trl.values = true := by
  decide +kernel
theorem c1321trr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321trr.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1321trl c1321trr (by decide +kernel) c1321trl_closed c1321trr_closed
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 12012161397
noncomputable def c1322tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304fccff300013333ccc00c00f003303cc
noncomputable def c1322tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc8cf2f3c833200c8c32f0c8f32
noncomputable def c1322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1322tll c1322tlr
noncomputable def c1322trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff80fe33fbcfe0cf8f3e00f8c3ef0fbf3e
noncomputable def c1322trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00ffff80030c0cc0f
noncomputable def c1322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1322trl c1322trr
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1322t⟩
theorem c1322tll_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tll.values = true := by
  decide +kernel
theorem c1322tlr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tlr.values = true := by
  decide +kernel
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1322tll c1322tlr (by decide +kernel) c1322tll_closed c1322tlr_closed
theorem c1322trl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322trl.values = true := by
  decide +kernel
theorem c1322trr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322trr.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1322trl c1322trr (by decide +kernel) c1322trl_closed c1322trr_closed
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 17132161397
noncomputable def c1323tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x10f30fccff30ccc00c00f00333ccc
noncomputable def c1323tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8f32fccbc320f0403230c8332
noncomputable def c1323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1323tll c1323tlr
noncomputable def c1323trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0cf8f3efcf8c3e3fcbff200fbc3e
noncomputable def c1323trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffffef3f83fe3ff8303
noncomputable def c1323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1323trl c1323trr
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1323t⟩
theorem c1323tll_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tll.values = true := by
  decide +kernel
theorem c1323tlr_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tlr.values = true := by
  decide +kernel
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1323tll c1323tlr (by decide +kernel) c1323tll_closed c1323tlr_closed
theorem c1323trl_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323trl.values = true := by
  decide +kernel
theorem c1323trr_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323trr.values = true := by
  decide +kernel
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1323trl c1323trr (by decide +kernel) c1323trl_closed c1323trr_closed
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 20972161397
noncomputable def c1324tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x10f30fccff30ccc00c00f00333ccc
noncomputable def c1324tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8f32fccbc320f0403230c8332
noncomputable def c1324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1324tll c1324tlr
noncomputable def c1324trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0cf8f3efcf8c3e3fcbff200fbc3e
noncomputable def c1324trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffffef3f83fe3ff8303
noncomputable def c1324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1324trl c1324trr
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1324t⟩
theorem c1324tll_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tll.values = true := by
  decide +kernel
theorem c1324tlr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tlr.values = true := by
  decide +kernel
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1324tll c1324tlr (by decide +kernel) c1324tll_closed c1324tlr_closed
theorem c1324trl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324trl.values = true := by
  decide +kernel
theorem c1324trr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324trr.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1324trl c1324trr (by decide +kernel) c1324trl_closed c1324trr_closed
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 22252161397
noncomputable def c1325tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc010cf300fcc0ff3030cc000c00cf00033003cc
noncomputable def c1325tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c80f320c3c8f0320330403c10c0c80332
noncomputable def c1325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1325tll c1325tlr
noncomputable def c1325trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf8003e0c0f83ff23f3c833f23cfc8fff2
noncomputable def c1325trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0f0300cfc0cfe03cf83f3e003f80303
noncomputable def c1325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1325trl c1325trr
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1325t⟩
theorem c1325tll_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tll.values = true := by
  decide +kernel
theorem c1325tlr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tlr.values = true := by
  decide +kernel
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1325tll c1325tlr (by decide +kernel) c1325tll_closed c1325tlr_closed
theorem c1325trl_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325trl.values = true := by
  decide +kernel
theorem c1325trr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325trr.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1325trl c1325trr (by decide +kernel) c1325trl_closed c1325trr_closed
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 23532161397
noncomputable def c1326tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00c00f00fc0ccc
noncomputable def c1326tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20cc8f32fcc8c3203043c100cbc32
noncomputable def c1326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1326tll c1326tlr
noncomputable def c1326trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf803ef3c8ff2ffc8c3e
noncomputable def c1326trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0c0c33f3cfcffe33fbcfe0ffbffe
noncomputable def c1326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1326trl c1326trr
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1326t⟩
theorem c1326tll_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tll.values = true := by
  decide +kernel
theorem c1326tlr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tlr.values = true := by
  decide +kernel
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1326tll c1326tlr (by decide +kernel) c1326tll_closed c1326tlr_closed
theorem c1326trl_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326trl.values = true := by
  decide +kernel
theorem c1326trr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326trr.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1326trl c1326trr (by decide +kernel) c1326trl_closed c1326trr_closed
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 24812161397
noncomputable def c1327tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc040c13f33fcc0004cccf3303f000c00f003303cc
noncomputable def c1327tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc80f233cbcf20cc8f3200c8c32f0cbf32
noncomputable def c1327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1327tll c1327tlr
noncomputable def c1327trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffe33fbcfe0ff8f3efcfbc3e00f8c3e0cf80fe
noncomputable def c1327trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f030c3c30cfc0ff
noncomputable def c1327tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1327trl c1327trr
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1327t⟩
theorem c1327tll_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tll.values = true := by
  decide +kernel
theorem c1327tlr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tlr.values = true := by
  decide +kernel
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1327tll c1327tlr (by decide +kernel) c1327tll_closed c1327tlr_closed
theorem c1327trl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327trl.values = true := by
  decide +kernel
theorem c1327trr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327trr.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1327trl c1327trr (by decide +kernel) c1327trl_closed c1327trr_closed
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 1836161397
noncomputable def c1328tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x138480ed944c612001e5130988007944261203b651098480079440000000060000049c71800008001e4913848007944
noncomputable def c1328tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc62803b572098a00ed5c84e2803b572138a00075c80112795e51309a00075c82628001d72318a00075c8
noncomputable def c1328tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3402823031108) c1328tlll c1328tllr
noncomputable def c1328tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x263003af14404c00ebc51c27003af14538480ebc510000000c80400038e3201261203af14718480ebc51
noncomputable def c1328tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1120000e0b18c1dabc5100092baf14498c1dabc51c63003af14404c1dabc51c27076af14538c1dabc51
noncomputable def c1328tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1343251987537) c1328tlrl c1328tlrr
noncomputable def c1328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19896038856) c1328tll c1328tlr
noncomputable def c1328trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x112793a27b184800089ec262000227800249c748e4c620000e080001e4e38200080001239384800089e
noncomputable def c1328trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc612001e2db18c00ed4ae0130795d2b898c00ed4ae2630001d2b938c00074aec630001d2b938c00ed4ae
noncomputable def c1328trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3340410844334) c1328trll c1328trlr
noncomputable def c1328trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc63003ca89c98c00f2a274e3003ca89c04c00f2a27c262001db2898480f28de000003c9c4f09c00f2a27
noncomputable def c1328trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc61203ca91c98480f2a474e1203ca91f18c1db2a27c27076ca89c98c1db2a274e3076ca89c0024af2a27
noncomputable def c1328trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20432235047) c1328trrl c1328trrr
noncomputable def c1328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590693215162) c1328trl c1328trr
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3339471291266) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x795c0791e4e01db271c0038000), (unpackWindows 12 3 5 0xc6309c6098c6138013184c7184a709261202240020000), c1328t⟩
theorem c1328tlll_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tlll.values = true := by
  decide +kernel
theorem c1328tllr_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tllr.values = true := by
  decide +kernel
theorem c1328tll_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3402823031108) c1328tlll c1328tllr (by decide +kernel) c1328tlll_closed c1328tllr_closed
theorem c1328tlrl_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tlrl.values = true := by
  decide +kernel
theorem c1328tlrr_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tlrr.values = true := by
  decide +kernel
theorem c1328tlr_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1343251987537) c1328tlrl c1328tlrr (by decide +kernel) c1328tlrl_closed c1328tlrr_closed
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19896038856) c1328tll c1328tlr (by decide +kernel) c1328tll_closed c1328tlr_closed
theorem c1328trll_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328trll.values = true := by
  decide +kernel
theorem c1328trlr_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328trlr.values = true := by
  decide +kernel
theorem c1328trl_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3340410844334) c1328trll c1328trlr (by decide +kernel) c1328trll_closed c1328trlr_closed
theorem c1328trrl_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328trrl.values = true := by
  decide +kernel
theorem c1328trrr_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328trrr.values = true := by
  decide +kernel
theorem c1328trr_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20432235047) c1328trrl c1328trrr (by decide +kernel) c1328trrl_closed c1328trrr_closed
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590693215162) c1328trl c1328trr (by decide +kernel) c1328trl_closed c1328trr_closed
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3339471291266) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 3116161397
noncomputable def c1329tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x44b699a4c259476b693096535ada4c01127a669300020007a240000000060000052071800001486de4096500eda4c
noncomputable def c1329tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x449e9099e00007a40e08002000048e0009481d23804b36995510001038c804000436f201012c7a655440448000382
noncomputable def c1329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1329tll c1329tlr
noncomputable def c1329trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23690ddab2a603b5b4aca99dad6d2b2a6d6b5b48899b5b4cc20009486d2f889980f4cc2226676d330aca980076d2
noncomputable def c1329trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x12cd6d20ac0025334b27012c76d20ac044b6909ee259476d279896535b49e601127a427b800000f4813
noncomputable def c1329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 645588273638) c1329trl c1329trr
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18445044126) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x290db6993d32d6d0eda00f46d207a41ad69dad01db481c0038000), (unpackWindows 5 3 5 0x96259402240020000), c1329t⟩
theorem c1329tll_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329tll.values = true := by
  decide +kernel
theorem c1329tlr_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329tlr.values = true := by
  decide +kernel
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1329tll c1329tlr (by decide +kernel) c1329tll_closed c1329tlr_closed
theorem c1329trl_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329trl.values = true := by
  decide +kernel
theorem c1329trr_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329trr.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 645588273638) c1329trl c1329trr (by decide +kernel) c1329trl_closed c1329trr_closed
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18445044126) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 5676161397
noncomputable def c1330tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04fccff300c13333ccc00c00f003303cc
noncomputable def c1330tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fc8f3230cbc320ccbf32
noncomputable def c1330tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1330tll c1330tlr
noncomputable def c1330trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe03f8cfef3f8f3e30fbc3e0cfbf3e
noncomputable def c1330trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0fcf0c30f3c3f0c3fff8303030c3c3
noncomputable def c1330tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1330trl c1330trr
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1330t⟩
theorem c1330tll_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tll.values = true := by
  decide +kernel
theorem c1330tlr_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tlr.values = true := by
  decide +kernel
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1330tll c1330tlr (by decide +kernel) c1330tll_closed c1330tlr_closed
theorem c1330trl_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330trl.values = true := by
  decide +kernel
theorem c1330trr_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330trr.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1330trl c1330trr (by decide +kernel) c1330trl_closed c1330trr_closed
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 8236161397
noncomputable def c1331tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30cccf3303cc3033c0c00c00f000300cc
noncomputable def c1331tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbf3233cbcf230cbc3203043c100c8f32
noncomputable def c1331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1331tll c1331tlr
noncomputable def c1331trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff80fe33fbcfe0cf8f3e00f8c3ef0fbf3e
noncomputable def c1331trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00ffff80030c0cc0f
noncomputable def c1331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1331trl c1331trr
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1331t⟩
theorem c1331tll_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tll.values = true := by
  decide +kernel
theorem c1331tlr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tlr.values = true := by
  decide +kernel
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1331tll c1331tlr (by decide +kernel) c1331tll_closed c1331tlr_closed
theorem c1331trl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331trl.values = true := by
  decide +kernel
theorem c1331trr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331trr.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1331trl c1331trr (by decide +kernel) c1331trl_closed c1331trr_closed
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 9516161397
noncomputable def c1332tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcc033303ccc0cf3000cc000c000f0033c030cc
noncomputable def c1332tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33320f0c8fc3200cc8f0320030403c10c0c80c32
noncomputable def c1332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3073) c1332tll c1332tlr
noncomputable def c1332trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e3cfc8fff2000f8f0f203cc83f323fcc8fcf2
noncomputable def c1332trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c030300c3c00fe0f0f8333e0fcf80cfe
noncomputable def c1332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c1332trl c1332trr
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1332t⟩
theorem c1332tll_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332tll.values = true := by
  decide +kernel
theorem c1332tlr_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332tlr.values = true := by
  decide +kernel
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3073) c1332tll c1332tlr (by decide +kernel) c1332tll_closed c1332tlr_closed
theorem c1332trl_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332trl.values = true := by
  decide +kernel
theorem c1332trr_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332trr.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c1332trl c1332trr (by decide +kernel) c1332trl_closed c1332trr_closed
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 10796161397
noncomputable def c1333tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c00f00333ccc
noncomputable def c1333tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233cbc320f0403230c8f32
noncomputable def c1333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1333tll c1333tlr
noncomputable def c1333trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1333trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fffef3f83fe3ff8303
noncomputable def c1333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1333trl c1333trr
noncomputable def c1333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1333tl c1333tr
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1333t⟩
theorem c1333tll_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tll.values = true := by
  decide +kernel
theorem c1333tlr_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tlr.values = true := by
  decide +kernel
theorem c1333tl_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1333tll c1333tlr (by decide +kernel) c1333tll_closed c1333tlr_closed
theorem c1333trl_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333trl.values = true := by
  decide +kernel
theorem c1333trr_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333trr.values = true := by
  decide +kernel
theorem c1333tr_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1333trl c1333trr (by decide +kernel) c1333trl_closed c1333trr_closed
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1333tl c1333tr (by decide +kernel) c1333tl_closed c1333tr_closed
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 12076161397
noncomputable def c1334tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10f30fccff30ccc00c00f00333ccc
noncomputable def c1334tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fc8f3200c8c32f0cbf32
noncomputable def c1334tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1334tll c1334tlr
noncomputable def c1334trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe03f8cfef3f8f3e30fbc3e0cfbf3e
noncomputable def c1334trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00ffff80030c0cc0f
noncomputable def c1334tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1334trl c1334trr
noncomputable def c1334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1334tl c1334tr
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1334t⟩
theorem c1334tll_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tll.values = true := by
  decide +kernel
theorem c1334tlr_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tlr.values = true := by
  decide +kernel
theorem c1334tl_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1334tll c1334tlr (by decide +kernel) c1334tll_closed c1334tlr_closed
theorem c1334trl_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334trl.values = true := by
  decide +kernel
theorem c1334trr_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334trr.values = true := by
  decide +kernel
theorem c1334tr_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1334trl c1334trr (by decide +kernel) c1334trl_closed c1334trr_closed
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1334tl c1334tr (by decide +kernel) c1334tl_closed c1334tr_closed
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 15916161397
noncomputable def c1335tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc0c33330cc3c330c0cc000c000f000333c0cc
noncomputable def c1335tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f33fccc30f333ccc33333cccc0f330fccc
noncomputable def c1335tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c1335tllll c1335tlllr
noncomputable def c1335tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff303fcccff30cfccccf30f3ccfcf33cfcc
noncomputable def c1335tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3043cc1cf304f0c10030430c1cc307f0c1
noncomputable def c1335tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262092) c1335tllrl c1335tllrr
noncomputable def c1335tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1335tlll c1335tllr
noncomputable def c1335tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffc10ff073fc13ff04f3c100f0433c1ccf07f3c1
noncomputable def c1335tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0cb3c323f0c80c32cc0c8f032fc0c83c32
noncomputable def c1335tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1335tlrll c1335tlrlr
noncomputable def c1335tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c8ff32ffcc83f32cccc8f332fcccb3f32
noncomputable def c1335tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc8f3f2fcfcbfcf2fc3cb3cf23f3cb33f2
noncomputable def c1335tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1335tlrrl c1335tlrrr
noncomputable def c1335tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1335tlrl c1335tlrr
noncomputable def c1335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261313) c1335tll c1335tlr
noncomputable def c1335trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3ecc0f8f03efc0fbc03efffc8003e300f8303e
noncomputable def c1335trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf8c33ef0cf8fc3ef30f83c3ecf0fbfc3e
noncomputable def c1335trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52286) c1335trlll c1335trllr
noncomputable def c1335trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfb3f3e3fcfbcf3e3ccfbf33e33cf83f3e
noncomputable def c1335trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33f80cfe333f8f0fe303fbc0fecc3fbf0fe
noncomputable def c1335trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1335trlrl c1335trlrr
noncomputable def c1335trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c1335trll c1335trlr
noncomputable def c1335trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff8f3fefcffbc3fe3f3fbfcfe30ffb33fe
noncomputable def c1335trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc0f33033cc0c0303cfff8fffeffff83303
noncomputable def c1335trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249854) c1335trrll c1335trrlr
noncomputable def c1335trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccffc33f0ccfc033fcfc0cff03ffc0cc33f
noncomputable def c1335trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcff3f3f3fcffcf3ffccfc0f3f33cfc3f3f
noncomputable def c1335trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62271) c1335trrrl c1335trrrr
noncomputable def c1335trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c1335trrl c1335trrr
noncomputable def c1335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212222) c1335trl c1335trr
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 7 3 2 0x3f3f30fc300), c1335t⟩
theorem c1335tllll_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tllll.values = true := by
  decide +kernel
theorem c1335tlllr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tlllr.values = true := by
  decide +kernel
theorem c1335tlll_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c1335tllll c1335tlllr (by decide +kernel) c1335tllll_closed c1335tlllr_closed
theorem c1335tllrl_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tllrl.values = true := by
  decide +kernel
theorem c1335tllrr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tllrr.values = true := by
  decide +kernel
theorem c1335tllr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262092) c1335tllrl c1335tllrr (by decide +kernel) c1335tllrl_closed c1335tllrr_closed
theorem c1335tll_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1335tlll c1335tllr (by decide +kernel) c1335tlll_closed c1335tllr_closed
theorem c1335tlrll_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tlrll.values = true := by
  decide +kernel
theorem c1335tlrlr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tlrlr.values = true := by
  decide +kernel
theorem c1335tlrl_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1335tlrll c1335tlrlr (by decide +kernel) c1335tlrll_closed c1335tlrlr_closed
theorem c1335tlrrl_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tlrrl.values = true := by
  decide +kernel
theorem c1335tlrrr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tlrrr.values = true := by
  decide +kernel
theorem c1335tlrr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1335tlrrl c1335tlrrr (by decide +kernel) c1335tlrrl_closed c1335tlrrr_closed
theorem c1335tlr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1335tlrl c1335tlrr (by decide +kernel) c1335tlrl_closed c1335tlrr_closed
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261313) c1335tll c1335tlr (by decide +kernel) c1335tll_closed c1335tlr_closed
theorem c1335trlll_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335trlll.values = true := by
  decide +kernel
theorem c1335trllr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335trllr.values = true := by
  decide +kernel
theorem c1335trll_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52286) c1335trlll c1335trllr (by decide +kernel) c1335trlll_closed c1335trllr_closed
theorem c1335trlrl_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335trlrl.values = true := by
  decide +kernel
theorem c1335trlrr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335trlrr.values = true := by
  decide +kernel
theorem c1335trlr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1335trlrl c1335trlrr (by decide +kernel) c1335trlrl_closed c1335trlrr_closed
theorem c1335trl_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c1335trll c1335trlr (by decide +kernel) c1335trll_closed c1335trlr_closed
theorem c1335trrll_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335trrll.values = true := by
  decide +kernel
theorem c1335trrlr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335trrlr.values = true := by
  decide +kernel
theorem c1335trrl_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249854) c1335trrll c1335trrlr (by decide +kernel) c1335trrll_closed c1335trrlr_closed
theorem c1335trrrl_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335trrrl.values = true := by
  decide +kernel
theorem c1335trrrr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335trrrr.values = true := by
  decide +kernel
theorem c1335trrr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62271) c1335trrrl c1335trrrr (by decide +kernel) c1335trrrl_closed c1335trrrr_closed
theorem c1335trr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c1335trrl c1335trrr (by decide +kernel) c1335trrl_closed c1335trrr_closed
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212222) c1335trl c1335trr (by decide +kernel) c1335trl_closed c1335trr_closed
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 17196161397
noncomputable def c1336tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c00f00333ccc
noncomputable def c1336tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233cbc320f0403230c8f32
noncomputable def c1336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1336tll c1336tlr
noncomputable def c1336trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1336trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffffef3f83fe3ff8303
noncomputable def c1336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1336trl c1336trr
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1336t⟩
theorem c1336tll_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tll.values = true := by
  decide +kernel
theorem c1336tlr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tlr.values = true := by
  decide +kernel
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1336tll c1336tlr (by decide +kernel) c1336tll_closed c1336tlr_closed
theorem c1336trl_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336trl.values = true := by
  decide +kernel
theorem c1336trr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336trr.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1336trl c1336trr (by decide +kernel) c1336trl_closed c1336trr_closed
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 18476161397
noncomputable def c1337tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10f30fccff30ccc00c00f00333ccc
noncomputable def c1337tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fc8f3200c8c32f0cbf32
noncomputable def c1337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1337tll c1337tlr
noncomputable def c1337trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe03f8cfef3f8f3e30fbc3e0cfbf3e
noncomputable def c1337trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fff0c33f3cffcc3fff8303330cfc3
noncomputable def c1337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1337trl c1337trr
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1337t⟩
theorem c1337tll_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tll.values = true := by
  decide +kernel
theorem c1337tlr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tlr.values = true := by
  decide +kernel
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1337tll c1337tlr (by decide +kernel) c1337tll_closed c1337tlr_closed
theorem c1337trl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337trl.values = true := by
  decide +kernel
theorem c1337trr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337trr.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1337trl c1337trr (by decide +kernel) c1337trl_closed c1337trr_closed
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 21036161397
noncomputable def c1338tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c00f00333ccc
noncomputable def c1338tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233cbc320f0403230c8f32
noncomputable def c1338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1338tll c1338tlr
noncomputable def c1338trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1338trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffffef3f83fe3ff8303
noncomputable def c1338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1338trl c1338trr
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1338t⟩
theorem c1338tll_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tll.values = true := by
  decide +kernel
theorem c1338tlr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tlr.values = true := by
  decide +kernel
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1338tll c1338tlr (by decide +kernel) c1338tll_closed c1338tlr_closed
theorem c1338trl_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338trl.values = true := by
  decide +kernel
theorem c1338trr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338trr.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1338trl c1338trr (by decide +kernel) c1338trl_closed c1338trr_closed
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 22316161397
noncomputable def c1339tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcc0030403cc0cf300fcc0c3300ccc000c000f0003303ccc
noncomputable def c1339tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc833323ccc83f32030c83c3200f0430323c0c8fc32
noncomputable def c1339tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1339tll c1339tlr
noncomputable def c1339trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f8fff2000f8303e0cfc8f3f23c3c83cf23f3c83ff2
noncomputable def c1339trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc030303c0c033f0fcf800fe00cf8333e03cf80cfe
noncomputable def c1339tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c1339trl c1339trr
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1339t⟩
theorem c1339tll_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tll.values = true := by
  decide +kernel
theorem c1339tlr_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tlr.values = true := by
  decide +kernel
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1339tll c1339tlr (by decide +kernel) c1339tll_closed c1339tlr_closed
theorem c1339trl_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339trl.values = true := by
  decide +kernel
theorem c1339trr_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339trr.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c1339trl c1339trr (by decide +kernel) c1339trl_closed c1339trr_closed
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 23596161397
noncomputable def c1340tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00c00f00fc0ccc
noncomputable def c1340tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbf3203cbc320f0403230c8f32
noncomputable def c1340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1340tll c1340tlr
noncomputable def c1340trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0cf8f3efcf8c3e3fcbff200fbc3e
noncomputable def c1340trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffffef3f83fe3ff8303
noncomputable def c1340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1340trl c1340trr
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1340t⟩
theorem c1340tll_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tll.values = true := by
  decide +kernel
theorem c1340tlr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tlr.values = true := by
  decide +kernel
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1340tll c1340tlr (by decide +kernel) c1340tll_closed c1340tlr_closed
theorem c1340trl_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340trl.values = true := by
  decide +kernel
theorem c1340trr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340trr.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1340trl c1340trr (by decide +kernel) c1340trl_closed c1340trr_closed
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 24876161397
noncomputable def c1341tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c100c8fccff300c13333ccc00c00f003303cc
noncomputable def c1341tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ff2ffc803efcc8cf2f0c83323ccbcf2
noncomputable def c1341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1341tll c1341tlr
noncomputable def c1341trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c1341trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0f0c33f3cfccff
noncomputable def c1341tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1341trl c1341trr
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1341t⟩
theorem c1341tll_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tll.values = true := by
  decide +kernel
theorem c1341tlr_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tlr.values = true := by
  decide +kernel
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1341tll c1341tlr (by decide +kernel) c1341tll_closed c1341tlr_closed
theorem c1341trl_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341trl.values = true := by
  decide +kernel
theorem c1341trr_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341trr.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1341trl c1341trr (by decide +kernel) c1341trl_closed c1341trr_closed
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 748209397
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33300f833e33c8c323cc8ff203040cc0f30cf000c03303fc03cd
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 748257397
noncomputable def c1343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccc3200fbffd0ff4ffdc0c8cfd0307c3d033003033c3cf0f007cfd
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1343t⟩
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  decide +kernel
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 812161397
noncomputable def c1344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330ccc03ec0fb333f3070c133070cc00c00cc0304c32
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1344t⟩
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  decide +kernel
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 3500161397
noncomputable def c1345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cbfc100cb3c1c3043c13f070013333ccc033003003c30f0c3300c1
noncomputable def c1345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff03ccf3f3cc30f3ccc333cccc0fe00f8c3ec3fbf33
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1345t⟩
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tl.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tr.values = true := by
  decide +kernel
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 8620161397
noncomputable def c1346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c33333cc00f0304c3200c0c0c033003e
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1346t⟩
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  decide +kernel
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 11180161397
noncomputable def c1347tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04fccff300c13333ccc00c00f003303cc
noncomputable def c1347tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef3c8ff2ffcbf3230cbc323cc8cf2
noncomputable def c1347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1347tll c1347tlr
noncomputable def c1347trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe33fbcfe0ffbf3ef0f833e3cf80fe
noncomputable def c1347trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0f0ccccf33fcc30f
noncomputable def c1347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1347trl c1347trr
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1347t⟩
theorem c1347tll_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tll.values = true := by
  decide +kernel
theorem c1347tlr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tlr.values = true := by
  decide +kernel
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1347tll c1347tlr (by decide +kernel) c1347tll_closed c1347tlr_closed
theorem c1347trl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347trl.values = true := by
  decide +kernel
theorem c1347trr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347trr.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1347trl c1347trr (by decide +kernel) c1347trl_closed c1347trr_closed
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 21420161397
noncomputable def c1348tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10f30fccff30ccc00c00f00333ccc
noncomputable def c1348tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef3c8ff2ffcbf3230cbc323cc8cf2
noncomputable def c1348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1348tll c1348tlr
noncomputable def c1348trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe33fbcfe0ffbf3ef0f833e3cf80fe
noncomputable def c1348trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3ffc3f0ccccf33fcc33f
noncomputable def c1348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1348trl c1348trr
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1348t⟩
theorem c1348tll_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tll.values = true := by
  decide +kernel
theorem c1348tlr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tlr.values = true := by
  decide +kernel
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1348tll c1348tlr (by decide +kernel) c1348tll_closed c1348tlr_closed
theorem c1348trl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348trl.values = true := by
  decide +kernel
theorem c1348trr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348trr.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1348trl c1348trr (by decide +kernel) c1348trl_closed c1348trr_closed
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 23980161397
noncomputable def c1349tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04fccff300c13333ccc00c03f003303cc
noncomputable def c1349tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef3c8ff2ffc80f2f0c8f32fcc8cf2
noncomputable def c1349tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1349tll c1349tlr
noncomputable def c1349trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe33fbcfe0ffbf3ef0f833e3cf80fe
noncomputable def c1349trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3ffc3f0ccccf33fcc33f
noncomputable def c1349tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1349trl c1349trr
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1349t⟩
theorem c1349tll_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tll.values = true := by
  decide +kernel
theorem c1349tlr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tlr.values = true := by
  decide +kernel
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1349tll c1349tlr (by decide +kernel) c1349tll_closed c1349tlr_closed
theorem c1349trl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349trl.values = true := by
  decide +kernel
theorem c1349trr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349trr.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1349trl c1349trr (by decide +kernel) c1349trl_closed c1349trr_closed
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
