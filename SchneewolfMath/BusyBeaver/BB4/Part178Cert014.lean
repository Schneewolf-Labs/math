import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c1293M : Machine 4 := unpackMachine4 20972949337
noncomputable def c1293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ffc0c0fef00fcc330f8c3d3cf40cc00c033003c4f3e
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1293t⟩
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  decide +kernel
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 20972949437
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f7ffc0ff0ffc03c40fc33f0c3c00c3c30f0f3cfc
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ffffbc03f0ffcfe0ff80fef3f4c3e33f8ffe
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 20972949457
noncomputable def c1295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00cc3d00c00fc03c4c3e
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1295t⟩
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  decide +kernel
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 20972949477
noncomputable def c1296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00cc3d00c00fc03c4c3e
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1296t⟩
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  decide +kernel
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 20972949497
noncomputable def c1297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00cc3d00c00fc03c4c3e
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1297t⟩
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  decide +kernel
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 20972949537
noncomputable def c1298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3ff00f10fc4cfc00c03f003f03fc
noncomputable def c1298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ffc0303f8cfe3ff8c3f
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1298t⟩
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tl.values = true := by
  decide +kernel
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tr.values = true := by
  decide +kernel
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 22253909217
noncomputable def c1299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfffc330fff0303fbc03f30cc3e03f43c230f40300cc00f13cf4f3e
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1299t⟩
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  decide +kernel
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 22255509217
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f230f8cfd0ff4ffd0fc4c3d00c03f003c40fd
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff00cc3f33f83fe3ffbc3f
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 23532949217
noncomputable def c1301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03fbc0330f403003c4c3e
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1301t⟩
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  decide +kernel
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 1772957237
noncomputable def c1302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30fbc0303c40300030c3d
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1302t⟩
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  decide +kernel
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 1772957337
noncomputable def c1303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30fbc0303c40300030c3d
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1303t⟩
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  decide +kernel
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 1772957537
noncomputable def c1304tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1c001a33005580d1bb800009bc6ee000046f1bb8015714a6ec00559a29bb000000000600ab60000a98015694a6ec000000d1bb8
noncomputable def c1304tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x178dca04ab600d14dc0000000ca040001a372812ad894a5370ab645294dc001c94de33000745378cc001c68de330ab61a294dc
noncomputable def c1304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736318482636) c1304tll c1304tlr
noncomputable def c1304trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb1bc5778abc80005d6000a0345778002a6f15de000a68de6b40558015cb12af2001a6b4002a5379ad000b14de6b4002800058e
noncomputable def c1304trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5580d3767015694dd91c055c537647015668dd91c00046f37175e560000c0c00000d371700009bcdc5c0558006647
noncomputable def c1304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232259) c1304trl c1304trr
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671115693) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x68de29ba5378de29bc40689a298a5294a40030000), (unpackWindows 4 3 5 0x2af202ac0028000), c1304t⟩
theorem c1304tll_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tll.values = true := by
  decide +kernel
theorem c1304tlr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tlr.values = true := by
  decide +kernel
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736318482636) c1304tll c1304tlr (by decide +kernel) c1304tll_closed c1304tlr_closed
theorem c1304trl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trl.values = true := by
  decide +kernel
theorem c1304trr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trr.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232259) c1304trl c1304trr (by decide +kernel) c1304trl_closed c1304trr_closed
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671115693) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 1772957557
noncomputable def c1305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30fbc0303c403000f0c3d
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1305t⟩
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  decide +kernel
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 5613117217
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4cf1f3c4c3dc0c40f100c303000c70f1
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff00c00f30fbc3e000f00f
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 5614717217
noncomputable def c1307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3fc0330f8003003cc3d33f403100c3c3003c4c32
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1307t⟩
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  decide +kernel
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 8172957217
noncomputable def c1308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3033cf3ef00ff0330f4f3d00c033003c4c3e
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1308t⟩
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  decide +kernel
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 10733117217
noncomputable def c1309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0f033cc3e33fbc030fc4c3d00c00f003c4302
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1309t⟩
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  decide +kernel
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 10733917217
noncomputable def c1310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3033cf3ef00ff033cf430200c00f130f4c3e
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1310t⟩
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  decide +kernel
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 10735517217
noncomputable def c1311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fc0ffc3ff0333fbc03f30cc3e3cf43320fc403003c00f130f4f3e
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  decide +kernel
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 12013117217
noncomputable def c1312tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c70f000c3030ccc0031
noncomputable def c1312tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8c023c08f3dffc4c3df0f7f3d
noncomputable def c1312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1312tll c1312tlr
noncomputable def c1312trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c303fc0c0033cfbf3ef3fbc03
noncomputable def c1312trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c1312tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1312trl c1312trr
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1312t⟩
theorem c1312tll_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tll.values = true := by
  decide +kernel
theorem c1312tlr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tlr.values = true := by
  decide +kernel
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1312tll c1312tlr (by decide +kernel) c1312tll_closed c1312tlr_closed
theorem c1312trl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312trl.values = true := by
  decide +kernel
theorem c1312trr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312trr.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1312trl c1312trr (by decide +kernel) c1312trl_closed c1312trr_closed
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 12014717217
noncomputable def c1313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff40f130f4f3df3c3ff000c3c30fcc0031
noncomputable def c1313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0c0cff00c3033cc8c3e3cfbf03
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1313t⟩
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tl.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tr.values = true := by
  decide +kernel
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 14572957237
noncomputable def c1314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfff0fbc3d30fbc03f3c40f133c4c0c00c3030f030c3d
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1314t⟩
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  decide +kernel
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 14572957337
noncomputable def c1315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3ef00c0f100c000c3030c3d
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1315t⟩
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  decide +kernel
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 14572957437
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3f00f130f7c3c00c3c3030f0cfc
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff3f4c3ef00ccff
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 14572957497
noncomputable def c1317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc0303c403030f0c3d
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1317t⟩
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  decide +kernel
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 14572957537
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4c3dfff03fc3ff00f133f3c3c03f03f000c3c3030f3cfc
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffcffef00cc3e33f7cfd33fbc3f
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 14572957577
noncomputable def c1319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e03f8cfd30f7c3df3f4cfcf3f0c3c00c3c30f0f00f1
noncomputable def c1319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc0330fcffef3f83fefffbc3f
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1319t⟩
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tl.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tr.values = true := by
  decide +kernel
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 14572957597
noncomputable def c1320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc0303c403030f0c3d
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1320t⟩
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  decide +kernel
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 15852957217
noncomputable def c1321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00c0ff30f403003c4c3e
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1321t⟩
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  decide +kernel
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 17132957217
noncomputable def c1322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00c0ff30f403003c4c3e
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1322t⟩
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  decide +kernel
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 18412957217
noncomputable def c1323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfff00cc3f30f403003c4c3e
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1323t⟩
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  decide +kernel
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 20972957237
noncomputable def c1324tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b2c00068542b5a6aee491ad69abb9242cb0001a1500029abb924000000006000001aaf18096200002e600569abb924
noncomputable def c1324tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x25868006aa50000000ca0400055e3281000a001aa94ad900d5c6c2b646abd781ad91aaf5e0016403571b1ad900d5c6c
noncomputable def c1324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23918736864) c1324tll c1324tlr
noncomputable def c1324trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xad69aaf4ae000a00012380029aaf48e015a6abd2b8ad6d5eb6c96cb0005db04002d5eb6c9015b57adb25ad6d5eb6c9
noncomputable def c1324trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ad480d5dbf6cb00355edc05480d5dbf2b5203576fc00000d5797961a00013780548000303c3520000c0cb2c00d57b7
noncomputable def c1324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844313781422) c1324trl c1324trr
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 767725500097) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1aa6abc0030000), (unpackWindows 11 3 5 0xd960b2c35b22b6402ca586b5ad2b5a02b40028000), c1324t⟩
theorem c1324tll_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tll.values = true := by
  decide +kernel
theorem c1324tlr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tlr.values = true := by
  decide +kernel
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23918736864) c1324tll c1324tlr (by decide +kernel) c1324tll_closed c1324tlr_closed
theorem c1324trl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trl.values = true := by
  decide +kernel
theorem c1324trr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trr.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844313781422) c1324trl c1324trr (by decide +kernel) c1324trl_closed c1324trr_closed
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 767725500097) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 20972957337
noncomputable def c1325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf83f130f4f3d3330fcc00c03f00c300f1
noncomputable def c1325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3f03ffcfff30ffc33ffbc03fc0fc3f
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1325t⟩
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tl.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tr.values = true := by
  decide +kernel
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 20972957397
noncomputable def c1326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf83f130f4f3d3330fcc00c00f00fc00f1
noncomputable def c1326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc33ffcfc0fff30ffc33ffbc03fc0fc3f
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1326t⟩
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tl.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tr.values = true := by
  decide +kernel
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 20972957437
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f40f13ff3ffc0fc4cfcf3f03f000c3c30f0f03fc
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffc03f0fccfef3f4c3e3ff80ff
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 20972957457
noncomputable def c1328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4ffd30f7c3d33f4ffc03c4cfc00c03f00ff03f1
noncomputable def c1328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff00fc3f30f8cfe3ff80ff
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1328t⟩
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tl.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tr.values = true := by
  decide +kernel
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 20972957477
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7ffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f03fccff3ffbffef0f8cfef3fbc03
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 20972957497
noncomputable def c1330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff03ffcfff00ccfe3ffbc3f30f40f10fc4cfc00c03f03ff0c3e
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1330t⟩
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  decide +kernel
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 20972957537
noncomputable def c1331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc0fff3ffc0333f8ffef0fcc3d03c43f10ff00300fc0cfc3ff0c3e
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1331t⟩
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  decide +kernel
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 20972957597
noncomputable def c1332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0fffc3f3ffbc0303fcc3e0fc4c3d3ff00300fc0cfc03c4cfe
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1332t⟩
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  decide +kernel
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 22252957217
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0fcffef00c0ff30f8cfd3ff43f100c00f130f4cfe
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 23533917217
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc303fff033cfbc03f30cf3d0f080f100c033030f4c3e
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 23535517217
noncomputable def c1335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fcffef00c0ff30f8c3d0fc80f100c03f00fc4cfe
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1335t⟩
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  decide +kernel
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 3181765277
noncomputable def c1336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303cc3e0008c02f0f8cf103c70f1c030030c0c000cc0c7cf1
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1336t⟩
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  decide +kernel
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 3181765377
noncomputable def c1337t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030c03c3002cc008303e300c400f1000c0000c300300002
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1337t⟩
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337t.values = true := by
  decide +kernel
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 3181765557
noncomputable def c1338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0f8c0230fbc0333c40f1c3c703c00c003cc0c7cf1
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1338t⟩
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  decide +kernel
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 3181765577
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c2cc308ccf1303c40cf1cc008c33c300c4c03c000c0033000cf000f1
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3c300f3c30cfcc3cc03c333ecccf8303e0f30b3cc2cc0f8f003
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 3181765597
noncomputable def c1340tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4031c0c433c00c003cc0f333c
noncomputable def c1340tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3e3cf8f0203c70f13008cc2
noncomputable def c1340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1340tll c1340tlr
noncomputable def c1340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c30fcc3f00ff30c00f303f0c3fc0c0c3cc0cc03f00c3033c0ccc3
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1340t⟩
theorem c1340tll_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tll.values = true := by
  decide +kernel
theorem c1340tlr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tlr.values = true := by
  decide +kernel
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1340tll c1340tlr (by decide +kernel) c1340tll_closed c1340tlr_closed
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tr.values = true := by
  decide +kernel
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 3181973217
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x334c0cd333c4c0f1033c4c00d300c43330cccc33030000c0303000cc000f1
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3c300f3c30cfcc3cc03c333ecccf8303e333373002cc0f8f003
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 3182621217
noncomputable def c1342tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x58bdef7c82e62000df20058806f7c8016237bdf20058bdf27b0000000006029738000180016237c9ec0058c9f27b0
noncomputable def c1342tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d2e000e4740003df2615000127c98540003e4c2810162f93df20000000328100012630a040003e4c615
noncomputable def c1342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23834064840) c1342tll c1342tlr
noncomputable def c1342trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa37c99940028e4ccd1016801c9974002c9ef945017201be5140028def945000af7be514002be4f945
noncomputable def c1342trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa00228bc002c9f28b20156000100c0028df28b2000a0001638002be4c8b2017201ca2c8002bdf28b2
noncomputable def c1342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 776181121922) c1342trl c1342trr
noncomputable def c1342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24159194017) c1342tl c1342tr
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x93e4f7c86f900727c9f27bdef78def00def9300018000), (unpackWindows 5 3 5 0xb92d2e02d00028000), c1342t⟩
theorem c1342tll_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tll.values = true := by
  decide +kernel
theorem c1342tlr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tlr.values = true := by
  decide +kernel
theorem c1342tl_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23834064840) c1342tll c1342tlr (by decide +kernel) c1342tll_closed c1342tlr_closed
theorem c1342trl_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342trl.values = true := by
  decide +kernel
theorem c1342trr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342trr.values = true := by
  decide +kernel
theorem c1342tr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 776181121922) c1342trl c1342trr (by decide +kernel) c1342trl_closed c1342trr_closed
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24159194017) c1342tl c1342tr (by decide +kernel) c1342tl_closed c1342tr_closed
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 3182629217
noncomputable def c1343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330f303c30ff00c33eccf8cc330cb0f1333703100c3c3003c4c3e
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1343t⟩
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  decide +kernel
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 3182637217
noncomputable def c1344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30f30fbc03303f0f1333703100c3c3003c4c32
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1344t⟩
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  decide +kernel
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 3182701217
noncomputable def c1345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdffc73f13fc703df3c70f133c703100c3c3003c43f1
noncomputable def c1345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff03fccff00cffefff8c0f33f8c3ef0fbffdcff4ffd30cbcfe
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1345t⟩
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tl.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tr.values = true := by
  decide +kernel
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 3183365377
noncomputable def c1346tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x35dd00078740034787e1d0abb7e1f8340174001e1d2cdd00078740000787e050002fe1fc2c000000006000007e071800001f87c600abb1e1f834
noncomputable def c1346tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x35dd0000ea1b374001fae400043e328101740003a86cdd0000ea1d775f87e1d00000003281d774787e1d000d7e1f874b375f87e1d000040e3281
noncomputable def c1346tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3083012798580) c1346tlll c1346tllr
noncomputable def c1346tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xbae80003826eba0000e08abb00076c12aec787db04abb7e1f6c10035f87fae6cdd7e1feb90034787fae6cdd1e1feb9d774787fae75dd7e1feb9
noncomputable def c1346tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1570fc3f697668000a9e6eba0002a7bbae8000a9e000a787d638002fe1f58e00010fc0e08002800058e000bf81d63800043f8996
noncomputable def c1346tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4101291115394) c1346tlrl c1346tlrr
noncomputable def c1346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3701456535225) c1346tll c1346tlr
noncomputable def c1346trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x176680f0afe06ba03c2bf81aec3f0fea6ebb0fc3fabbaec3f0feaeeba03c3fa800043f0fea5d9a03c3fa81ae80f0fea6eba03c3fa9766c3f0fea
noncomputable def c1346trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa00234becda8000403d76a000100c055c3f0b1f6ebb0fc2bfbbaec3f0afeeeba03c2bf9766c3f0afe06bb0fc2bf80558000403
noncomputable def c1346trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1902268844798) c1346trll c1346trlr
noncomputable def c1346trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3bae8008d575d9a03bb55d7668008d5706ba002355dbae8008d57b36bf87dd0f5dafe1f743d76a001dd0ecda9e1f743d76a787dd0c00043eed4f
noncomputable def c1346trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1570fc2dfc0099e1f7630027f87dd8c05580f0b7f06bb0fbb55dbaec3eed576eba03bb55fbae80eed575d9b0fbb55fbaec3eed57
noncomputable def c1346trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115562442071) c1346trrl c1346trrr
noncomputable def c1346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3082310154051) c1346trl c1346trr
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672075754) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1f87cf0fc3f001e1f81c0038000), (unpackWindows 12 3 5 0xeebadd741aeebbab37402e800d15765d9a02ac0028000), c1346t⟩
theorem c1346tlll_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tlll.values = true := by
  decide +kernel
theorem c1346tllr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tllr.values = true := by
  decide +kernel
theorem c1346tll_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3083012798580) c1346tlll c1346tllr (by decide +kernel) c1346tlll_closed c1346tllr_closed
theorem c1346tlrl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tlrl.values = true := by
  decide +kernel
theorem c1346tlrr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tlrr.values = true := by
  decide +kernel
theorem c1346tlr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4101291115394) c1346tlrl c1346tlrr (by decide +kernel) c1346tlrl_closed c1346tlrr_closed
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3701456535225) c1346tll c1346tlr (by decide +kernel) c1346tll_closed c1346tlr_closed
theorem c1346trll_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346trll.values = true := by
  decide +kernel
theorem c1346trlr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346trlr.values = true := by
  decide +kernel
theorem c1346trl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1902268844798) c1346trll c1346trlr (by decide +kernel) c1346trll_closed c1346trlr_closed
theorem c1346trrl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346trrl.values = true := by
  decide +kernel
theorem c1346trrr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346trrr.values = true := by
  decide +kernel
theorem c1346trr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115562442071) c1346trrl c1346trrr (by decide +kernel) c1346trrl_closed c1346trrr_closed
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3082310154051) c1346trl c1346trr (by decide +kernel) c1346trl_closed c1346trr_closed
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672075754) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 3183365397
noncomputable def c1347tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc4cfcc300c4cc3100f30c3cc000c0c0cc333300fcc
noncomputable def c1347tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f2ccccb3f320c3cb303203cc4cf31003c73c32
noncomputable def c1347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1347tll c1347tlr
noncomputable def c1347trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0030c0f83c3e0000c3ff2cf3c833f2ccfcb3ff2
noncomputable def c1347trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f3fc0c300f0303c0f033f00c33033cc0c3f03
noncomputable def c1347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3075) c1347trl c1347trr
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1347t⟩
theorem c1347tll_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tll.values = true := by
  decide +kernel
theorem c1347tlr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tlr.values = true := by
  decide +kernel
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1347tll c1347tlr (by decide +kernel) c1347tll_closed c1347tlr_closed
theorem c1347trl_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347trl.values = true := by
  decide +kernel
theorem c1347trr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347trr.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3075) c1347trl c1347trr (by decide +kernel) c1347trl_closed c1347trr_closed
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 3183365557
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc703100c00fcc3f00f1
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303ccfeffc4c3230fbcfe
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 3183365597
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303e0c3f8c3f100fc703f1cc0cbc031003c7c0fc000c0c0fc300c700f1
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fcfc3ccf0f03c3f0f0ff3c3c300fcc03f33c33c00c33c33cf0cf00f
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 3183573217
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3334cccd033c4ccf130334c031003c43330000c00330cccc0c0f1
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3cfcc30c03f300fcccf8f0030c0fb303e0ccf8f0c3
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 3183893217
noncomputable def c1351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33fc0f033fc0330fbc3e303c00d33c7cf103c4030c0c3031c3c4c32
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1351t⟩
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  decide +kernel
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 3183973217
noncomputable def c1352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c40f100c00f0c3c30f1
noncomputable def c1352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf303fc0f033fcfe30c8c3e33fbc03
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1352t⟩
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tl.values = true := by
  decide +kernel
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tr.values = true := by
  decide +kernel
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 4461813217
noncomputable def c1353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3fcc3303fc0330f8f3efc0f30203370023cc003030c033003c70c2
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1353t⟩
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  decide +kernel
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 4461829217
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3fcc3303fc0330f8f3efc0f302c00830203c403030c0f3003370c2
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 4461909217
noncomputable def c1355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c203f7002cc08f3000c0c300cc00f1
noncomputable def c1355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ff30ffc3303fc03cf08c3e3cfbf03
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1355t⟩
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tl.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tr.values = true := by
  decide +kernel
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 4462637217
noncomputable def c1356tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc330f00f3c33cf0cccc33f30000c33030cf0c030f0
noncomputable def c1356tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcd00f34c3cd03f34c0cd0ffc33ff0003c4cccd
noncomputable def c1356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1356tll c1356tlr
noncomputable def c1356trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0030c0f83c3e0000c0f32330c8033230cc8cf32
noncomputable def c1356trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f3fc0c300f0303c0f033f00c33033cc0c3f03
noncomputable def c1356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3075) c1356trl c1356trr
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1356t⟩
theorem c1356tll_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tll.values = true := by
  decide +kernel
theorem c1356tlr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tlr.values = true := by
  decide +kernel
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1356tll c1356tlr (by decide +kernel) c1356tll_closed c1356tlr_closed
theorem c1356trl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trl.values = true := by
  decide +kernel
theorem c1356trr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trr.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3075) c1356trl c1356trr (by decide +kernel) c1356trl_closed c1356trr_closed
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 4462693217
noncomputable def c1357tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xba5801beb00a96006fac0625801beb000003eab18000000000600b09800018064260000600002806fac0
noncomputable def c1357tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000123805800037cd4b20000df352c48df5bb10001558ca040000df5595015237d6ec53748df5bb1
noncomputable def c1357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1357tll c1357tlr
noncomputable def c1357trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xba6e01bd358a9b806f4d6626e01bd3592c8000099aba580001238002beab48e01600002668a96006f4d6
noncomputable def c1357trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4dd2000d8fc0548df562f4b12000d8fd89600068274b120000c0c00280068272a58001a09ee960006827
noncomputable def c1357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796803) c1357trl c1357trr
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1689532761230) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdf500defaac0018000), (unpackWindows 13 3 5 0x5d37626e54dd2c800b0ba58c4b0a9626e94b1202a40028000), c1357t⟩
theorem c1357tll_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357tll.values = true := by
  decide +kernel
theorem c1357tlr_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357tlr.values = true := by
  decide +kernel
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1357tll c1357tlr (by decide +kernel) c1357tll_closed c1357tlr_closed
theorem c1357trl_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357trl.values = true := by
  decide +kernel
theorem c1357trr_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357trr.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796803) c1357trl c1357trr (by decide +kernel) c1357trl_closed c1357trr_closed
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1689532761230) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 4462701217
noncomputable def c1358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f100c0c3003c43f1
noncomputable def c1358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303ccfec3f703230fbcfe
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1358t⟩
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  decide +kernel
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 4463413217
noncomputable def c1359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f20f37032ccc8ff000c033033c00f1
noncomputable def c1359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3ffc3303ff0330f8f3ef00fcc3
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1359t⟩
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tl.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tr.values = true := by
  decide +kernel
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 8300805237
noncomputable def c1360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00cc0f03c40300030c3e
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1360t⟩
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  decide +kernel
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 8300965257
noncomputable def c1361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f030031c0c700c00c30300030c0c
noncomputable def c1361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303cc3e33c7cf1300bc3e
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1361t⟩
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tl.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tr.values = true := by
  decide +kernel
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 8301125257
noncomputable def c1362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03303f0f13008c3e00c703100c000cc0300f1
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1362t⟩
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  decide +kernel
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 8301285257
noncomputable def c1363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc0fc008c0230f80f1c3c700c00c000c00c4002
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1363t⟩
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  decide +kernel
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 8301445257
noncomputable def c1364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303f003300fc0303c4c0200c000c00c4c3e
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1364t⟩
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  decide +kernel
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 8301765257
noncomputable def c1365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3ef00c0f100c000c00c4c02
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1365t⟩
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  decide +kernel
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 8302085257
noncomputable def c1366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303cc3e300fc0303c4c0200c000c00c403e
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1366t⟩
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  decide +kernel
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 8302245257
noncomputable def c1367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30fbc03003c0f100c000c00c4c02
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1367t⟩
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  decide +kernel
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 8302725257
noncomputable def c1368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303fc32c3c4c3230fbc3100c70313030030003300cf0300f1
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1368t⟩
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  decide +kernel
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 8302885257
noncomputable def c1369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0ff0cb0f130c8c3ec0c7c0c00c700c00c000c30300f1
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1369t⟩
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  decide +kernel
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 8303045257
noncomputable def c1370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3ef00c0f100c000c00c4c32
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1370t⟩
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  decide +kernel
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 8303685257
noncomputable def c1371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30f80fef00c0f100c000c00c4c32
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1371t⟩
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  decide +kernel
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 8303845257
noncomputable def c1372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8c323cc8cf200c433100c033000300f1
noncomputable def c1372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f033fcc33cfbc03fc0ffc3
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1372t⟩
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  decide +kernel
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 8300965277
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc0303c40300030002
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 8301125277
noncomputable def c1374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc0f0008c0230fb03103c700c00c000c00c70f1
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1374t⟩
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  decide +kernel
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 8301285277
noncomputable def c1375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc0303c40300030002
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1375t⟩
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  decide +kernel
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 8301445277
noncomputable def c1376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003f00c00200c000c03c4c3e
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1376t⟩
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  decide +kernel
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 8301765277
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc0303c40300030002
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 8302085277
noncomputable def c1378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc0303c40300030002
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1378t⟩
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  decide +kernel
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 8302245277
noncomputable def c1379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003f00c00200c000c03c4c3e
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1379t⟩
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  decide +kernel
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 8302725277
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303fc3200cb03230f80f130c7c313030030003300cf0330f1
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 8302885277
noncomputable def c1381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0ff0cb03230c8c3ec3c7c0c03c700c00c000c3030032
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1381t⟩
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  decide +kernel
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 8303045277
noncomputable def c1382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f300fc03003c03200c000c03c4c3e
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1382t⟩
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  decide +kernel
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 8303525277
noncomputable def c1383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc0303c40300030032
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1383t⟩
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  decide +kernel
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 8303685277
noncomputable def c1384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0fc8c3ef00c03200c000c03c40f2
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1384t⟩
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  decide +kernel
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 8303845277
noncomputable def c1385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0ff30cc0ffc0fc030c0c0c33cf833230f80f100c000c00c8003
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1385t⟩
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  decide +kernel
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 8300805297
noncomputable def c1386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f000fc0303c40300030c3e
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1386t⟩
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  decide +kernel
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 8300805337
noncomputable def c1387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00cc0f03c40300030c3e
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1387t⟩
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  decide +kernel
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 8301125357
noncomputable def c1388tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c7c0310c0c73031f00300031000c0000c30030c031
noncomputable def c1388tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300f0c0f8f0030c03cf002003c43002cc00bf002
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c1388t⟩
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tl.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tr.values = true := by
  decide +kernel
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 8301285357
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf031fc0c43031300c7c031cc0c7c00c000c7000c000c0000c300330031
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fcc03c303e3c00bf0023c00fc0020c00b0002c03c400023000b3002
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 8301445357
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303f003300fc0303c4c0200c000c00c4c3e
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 8301765357
noncomputable def c1391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3ef00c0f100c000c00c4c02
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1391t⟩
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  decide +kernel
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 8302085357
noncomputable def c1392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303cc3e300fc0303c4c0200c000c00c403e
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1392t⟩
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  decide +kernel
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 8302245357
noncomputable def c1393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30fbc03003c0f100c000c00c4c02
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1393t⟩
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  decide +kernel
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 8302725357
noncomputable def c1394t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030c03c3032fc0c8303e3c0c7f031000c0000c000c400f1
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1394t⟩
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394t.values = true := by
  decide +kernel
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 8302885357
noncomputable def c1395t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ff0320c0f8f003003c43032000c0000c000c4f032
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1395t⟩
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395t.values = true := by
  decide +kernel
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 8303045357
noncomputable def c1396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3ef00c0f100c000c00c4c32
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1396t⟩
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  decide +kernel
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 8303365357
noncomputable def c1397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03303cff230c8cf230f80310cc40cc00c000c0f300f1
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1397t⟩
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  decide +kernel
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 8303685357
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30f80fef00c0f100c000c00c4c32
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 8303845357
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303cf0ffc0cf3ef00fcc33cc80f130c800c00c033000c4c3e
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 8300965377
noncomputable def c1400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc0303c40300030002
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1400t⟩
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  decide +kernel
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 8301125377
noncomputable def c1401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03303cc02000b00230fb03103c700c00c000c00c70f1
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1401t⟩
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  decide +kernel
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 8301285377
noncomputable def c1402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc0303c40300030002
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1402t⟩
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  decide +kernel
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 8301445377
noncomputable def c1403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003f00c00200c000c03c4c3e
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1403t⟩
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  decide +kernel
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 8301765377
noncomputable def c1404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc0303c40300030002
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1404t⟩
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  decide +kernel
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 8302085377
noncomputable def c1405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc0303c40300030002
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1405t⟩
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  decide +kernel
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 8302245377
noncomputable def c1406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003f00c00200c000c03c4c3e
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1406t⟩
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  decide +kernel
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 8302725377
noncomputable def c1407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcbc3103c7c0c00c000c3030c31
noncomputable def c1407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc0300f8c3ef0fbc03
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1407t⟩
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tl.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tr.values = true := by
  decide +kernel
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 8302885377
noncomputable def c1408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cc0330fbc3ef00fc3200c8c32f0300300030c0c03c403e
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1408t⟩
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  decide +kernel
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 8303045377
noncomputable def c1409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f300fc03003c03200c000c03c4c3e
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1409t⟩
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  decide +kernel
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 8303365377
noncomputable def c1410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f300cc3e33fbc0300c80f10fc400c00c00f0303003e
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1410t⟩
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  decide +kernel
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 8303525377
noncomputable def c1411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc0303c40300030032
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1411t⟩
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  decide +kernel
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 8303685377
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0fc8c3ef00c03200c000c03c40f2
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 8303845377
noncomputable def c1413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f030c303fc0fcc3000cc3e3cf80f100c000c00cbc03
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1413t⟩
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  decide +kernel
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 8300805397
noncomputable def c1414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f000fc0303c40300030c3e
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1414t⟩
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  decide +kernel
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 8300965457
noncomputable def c1415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303cc3ef3c7c02f0f80f130c7c3130f0030c0c003cf0f0cf1
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1415t⟩
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  decide +kernel
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 8301125457
noncomputable def c1416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303fc02c3c4c0230fbc31c0c4c3130f003000f303cf0f00f1
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1416t⟩
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  decide +kernel
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 8301285457
noncomputable def c1417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303fc02000b00230f80f130c7c3130f003000f303cf0f30f1
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1417t⟩
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  decide +kernel
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 8301445457
noncomputable def c1418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f300cc3ec00fc0303c4c31f0c4c3c00c003cf0f3c02
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1418t⟩
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  decide +kernel
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 8301765457
noncomputable def c1419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff008c3ef00cc31f0c4c3c00c003cf0f00f1
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1419t⟩
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  decide +kernel
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 8302085457
noncomputable def c1420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3ef00c0f100c003c30c7c02
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1420t⟩
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  decide +kernel
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 8302245457
noncomputable def c1421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3ef00c0f100c003c30c7c02
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1421t⟩
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  decide +kernel
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 8302725457
noncomputable def c1422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0c8c3ef00cc31f0c4c3c00c003cf0f00f1
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1422t⟩
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  decide +kernel
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 8302885457
noncomputable def c1423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0c8c3ef00cc31f0c4c3c00c003cf0f00f1
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1423t⟩
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  decide +kernel
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 8303045457
noncomputable def c1424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0c8c3ef00cc31f0c4c3c00c003cf0f00f1
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1424t⟩
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  decide +kernel
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 8303685457
noncomputable def c1425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3f8c3e33fbc0303c4c31f0c4c3c00c003cf0f3c32
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1425t⟩
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  decide +kernel
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 8303845457
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3c30c7c31f0f033c00c003c30f0f3c
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333fc3ef3c7c3230fbc03
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 8300965477
noncomputable def c1427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0f30f8c02f00bc3e33c7c3c03c403c00c303030f3cf1
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1427t⟩
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  decide +kernel
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 8301125477
noncomputable def c1428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc0230fbc03c0c40f100c003cc0f30f1
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1428t⟩
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  decide +kernel
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 8301285477
noncomputable def c1429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03303f0023008c3e03c70f100c003cc0f0002
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1429t⟩
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  decide +kernel
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 8301445477
noncomputable def c1430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc03f00c00f3008c3e00c003c03c7003
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1430t⟩
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  decide +kernel
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 8301765477
noncomputable def c1431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc0303c403000f0c02
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1431t⟩
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  decide +kernel
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 8302085477
noncomputable def c1432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc03f00c00f300803e00c003c03c4c3e
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1432t⟩
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  decide +kernel
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 8302245477
noncomputable def c1433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc03003cc0200c003c03c4c3e
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1433t⟩
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  decide +kernel
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 8302725477
noncomputable def c1434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0c8c3ef00fc3103c4c3c00c003cf0f0c32
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1434t⟩
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  decide +kernel
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 8302885477
noncomputable def c1435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc3230fbc03f0f00f100c003c30f0c32
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1435t⟩
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  decide +kernel
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 8303045477
noncomputable def c1436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc0303c403000f0c32
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1436t⟩
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  decide +kernel
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 8303365477
noncomputable def c1437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3ef00c0f100c003c03f0c32
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1437t⟩
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  decide +kernel
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 8303685477
noncomputable def c1438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fef00cc3200c003c03c4c3e
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1438t⟩
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  decide +kernel
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 8303845477
noncomputable def c1439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3c0cff30fc03fc0cc0f30f8c323cc803c00c033003c4f3e
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1439t⟩
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  decide +kernel
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 8300805497
noncomputable def c1440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc03003cc3e00c003c03c4c03
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1440t⟩
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  decide +kernel
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 8300805537
noncomputable def c1441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf80fc03c43f100f0c3c00c00f00fc0f3c
noncomputable def c1441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0ff30ffc33ffbc03fc0cc0f
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1441t⟩
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tl.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tr.values = true := by
  decide +kernel
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 8300805557
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00cc0f03c403000f0c3e
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 8300965577
noncomputable def c1443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc0303c403000f00c2
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1443t⟩
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  decide +kernel
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 8301285577
noncomputable def c1444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc03f00c00f030803e00c003c03c4c3e
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1444t⟩
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  decide +kernel
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 8301445577
noncomputable def c1445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc03003c0c200c003c03c4c3e
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1445t⟩
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  decide +kernel
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 8301765577
noncomputable def c1446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0ff00ff03f30c0c230f803c00c033003c4f3e
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1446t⟩
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  decide +kernel
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 8302085577
noncomputable def c1447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3ff033cfbc03f30c30203080f100c003c0008c3e
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1447t⟩
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  decide +kernel
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 8302245577
noncomputable def c1448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3ff03f00c303f30cc3e3cf80f100c003c0308003
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1448t⟩
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  decide +kernel
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 8302565577
noncomputable def c1449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30f80fef00c0f100c003c30f00f2
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1449t⟩
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  decide +kernel
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 8302885577
noncomputable def c1450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc0303c403000f00f2
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1450t⟩
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  decide +kernel
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 8303045577
noncomputable def c1451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc0303c403000f00f2
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1451t⟩
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  decide +kernel
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 8303365577
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e03f83f103c8c3e30f0f3c00c03f000f00f1
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0ff30ffc33ffbc03fc0cc0f
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 8303525577
noncomputable def c1453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03f8cfef00c3f103c8c3c00c003c03c4c3e
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1453t⟩
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  decide +kernel
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 8303685577
noncomputable def c1454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3ef00c0f200c003c03c43f2
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1454t⟩
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  decide +kernel
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 8303845577
noncomputable def c1455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fff0cc0ff30c303fc0c3c3000cc3e3cf80f100c003c03cbc03
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1455t⟩
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  decide +kernel
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 8300805597
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c0c30c0ff03f30cf3e000c0f100c003c30fbc03
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 9580813217
noncomputable def c1457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00cc0f003403003c4c3e
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1457t⟩
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  decide +kernel
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 9581789217
noncomputable def c1458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc03003403003c4002
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1458t⟩
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  decide +kernel
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 9583389217
noncomputable def c1459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303c0fec0c8c3e33f83cd0034c0d03c403003c0cf00fc4032
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1459t⟩
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  decide +kernel
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 9580837217
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f000fc03003403003c4c3e
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 9580853217
noncomputable def c1461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00cc0f003403003c4c3e
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1461t⟩
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  decide +kernel
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 9582621217
noncomputable def c1462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1003430df3c3ff000c3c30fcc0031
noncomputable def c1462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3fcc3ff0cc0f3cfbc0330c8f3230fbf03
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1462t⟩
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tl.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tr.values = true := by
  decide +kernel
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 9581829217
noncomputable def c1463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc03003403003c4002
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1463t⟩
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  decide +kernel
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 9582629217
noncomputable def c1464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03303c3320f3403230f80f10034cf000c0c303fc00cd
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1464t⟩
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  decide +kernel
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 9580877217
noncomputable def c1465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f000fc03003403003c4c3e
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1465t⟩
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  decide +kernel
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 9580893237
noncomputable def c1466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf40f133c7cf1f0c0c0c00c303030c3c0c
noncomputable def c1466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0fbc03303fcfdf0f40fd33f4c3e
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1466t⟩
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tl.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tr.values = true := by
  decide +kernel
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 9580893337
noncomputable def c1467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fd30fbc0330300f100c0c30003003d
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1467t⟩
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  decide +kernel
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 9580893357
noncomputable def c1468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f4c3ef00c0f100c0c30303003d
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1468t⟩
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  decide +kernel
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 9580893437
noncomputable def c1469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303fcfd03f4cfd30f8c3d03c403d30f003030c3c30f0f3c3d
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1469t⟩
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  decide +kernel
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 9580893497
noncomputable def c1470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f4c3ef00c0f100c0c3030f003d
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1470t⟩
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  decide +kernel
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 9580893537
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf13ff3ffcf3f00fc33f03fc30f03f0ffc3c3000c0c30f3c3c3c
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf303cffef00fc0f30f8cfd3ff4f3d00f4c3d03f4cfe
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 9580893557
noncomputable def c1472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f4c3ef00c0f100c0c3030f003d
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1472t⟩
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  decide +kernel
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 9580893577
noncomputable def c1473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3e03fbc0303c403d00c0c3030f00fd
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1473t⟩
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  decide +kernel
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 9580933237
noncomputable def c1474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03ccfe30f4c3ef00c0f10fc400c00c00f0033003d
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1474t⟩
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  decide +kernel
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 9580933257
noncomputable def c1475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8cfef00c3f100f40cc00c00f003c4c3d
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1475t⟩
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  decide +kernel
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 9580933337
noncomputable def c1476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0fc403d30f40cc00c033003c00f1
noncomputable def c1476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fc0f3c3fcc333fbc03fc0cc0f
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1476t⟩
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tl.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tr.values = true := by
  decide +kernel
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 9580933397
noncomputable def c1477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e00f4c3d30f80f100c00f003303f1
noncomputable def c1477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3ff03000fc030c0fcc3
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1477t⟩
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tl.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tr.values = true := by
  decide +kernel
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 9580933437
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc30f3c3c00c3c3003c00fc
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3e33fbc03f0f4cfd0fc403d30f7cfd
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 9580933457
noncomputable def c1479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8cfef00c3f100f40fc00c00f003c4c3d
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1479t⟩
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  decide +kernel
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 9580933477
noncomputable def c1480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8cfef00c3f100f40fc00c00f003c4c3d
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1480t⟩
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  decide +kernel
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 9580933497
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8cfef00c3f100f40fc00c00f003c4c3d
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 9580933537
noncomputable def c1482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf803d30f4f3d03f00f100c00f00fc03f1
noncomputable def c1482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0ff30ffc33ffbc03fc0cc0f
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1482t⟩
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tl.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tr.values = true := by
  decide +kernel
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 9580933557
noncomputable def c1483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8cfef00c3f100f40fc00c00f003c4c3d
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1483t⟩
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  decide +kernel
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 9580933597
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ffe3cf4c3e3cf83f100f40fc00c00f003c4c3d
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3c3c3ff0ff03f00c303f30cc0f
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 9580941217
noncomputable def c1485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00cc0f00f403003c4c3e
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1485t⟩
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  decide +kernel
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 9581909217
noncomputable def c1486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0ff00ff03f30c0c230f80f100c033000f4f3e
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1486t⟩
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  decide +kernel
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 9583509217
noncomputable def c1487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e03f8f3d03c8c3e0fc403d00c03f003c4c3d
noncomputable def c1487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0ff30ffc33ffbc03fc0cc0f
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1487t⟩
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tl.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tr.values = true := by
  decide +kernel
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 9580957217
noncomputable def c1488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c0c30c0ff03f30cf3e000c03d00c00f130fbc03
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1488t⟩
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  decide +kernel
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 10861765217
noncomputable def c1489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f300fc03003c03e00c00f10008c3e
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1489t⟩
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  decide +kernel
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 10861973217
noncomputable def c1490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f30f8c03f00c00230080f100c0031003403e
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1490t⟩
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  decide +kernel
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 10862053217
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cc0330f8cfef00cc0200f400203c403003c00310fc403e
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 10862613217
noncomputable def c1492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e033403200f8f3000c0c300cc00f1
noncomputable def c1492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c00f303ff03300fc033c0fcc3
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1492t⟩
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tl.values = true := by
  decide +kernel
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tr.values = true := by
  decide +kernel
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 10862693217
noncomputable def c1493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe3ff8c3e00c803e3cf80f10fc4f3000c0c300fc00fd
noncomputable def c1493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3ffc3003ff03f00cf03f30cc0f
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1493t⟩
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tl.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tr.values = true := by
  decide +kernel
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 10863365217
noncomputable def c1494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc0333f8c03003c03200f80f100c00f00fc4c3e
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1494t⟩
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  decide +kernel
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 10863525217
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f300fc03003c03e00c00f100c8c3e
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 14700853257
noncomputable def c1496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c0f100c3c300c30ccd
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1496t⟩
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  decide +kernel
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 14700853457
noncomputable def c1497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f30f8ccdf337c3e33c7f3c03c433c00c3c303cf3cf1
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1497t⟩
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  decide +kernel
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
