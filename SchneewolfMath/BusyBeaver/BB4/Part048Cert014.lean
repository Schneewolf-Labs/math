import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part048
noncomputable def c1370M : Machine 4 := unpackMachine4 21890868487
noncomputable def c1370tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f1fc3c430f1000c70031cc3c430cccc330f00c000003000fc033f0cc
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ffc03fc03cbc0f2f000c003dc00f4f3f1c0fc7c3f1fcfc400f2
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1370t⟩
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tl.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 21954868487
noncomputable def c1371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03c40031303c4f00c000003000cc03030cc
noncomputable def c1371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fcc003f000f0032cc3c403f1000f400f2
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c1371t⟩
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 2) c1371tl.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 2) c1371tr.values = true := by
  decide +kernel
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 2) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 22658868487
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03f3c0cff033f00cc003d003cb3033cc3c400310c3c4f00c0000030000c33003f1
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 2) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 23042868487
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff0fc80f233c8ff200f40310fc4ccc0000c003f303fd
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 24386868487
noncomputable def c1374tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f130fc7c3f100fc40031c00c703f13c33030cccc330c00c000003000f0033f0cc
noncomputable def c1374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c03ffc30cc03fcc30f00030c30cf0c3303c800f2c03c8003d3cfc7f3f1c00f7c0f2
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1374t⟩
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tl.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tr.values = true := by
  decide +kernel
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 24450868487
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff403dc0f70fd3f300310000c0033303f1
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3f0f03fc3fcff203c8cf20fc8cc3
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 24706868487
noncomputable def c1376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ff33f030c03d03c8cc300c430c33303000000c003c003f1
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1376t⟩
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  decide +kernel
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 24770868487
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ff33f0cf40f2330c0310fc4f000000c00333003d
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 25346868487
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc43f10f30fcc00c43c03f00f000000c003300ccc
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff0fccff30cf40f233cf03f
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 25410868487
noncomputable def c1379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff33cc0f20fc8ff300f40310fc4ccc0000c003f303fd
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1379t⟩
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  decide +kernel
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 207668567
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3003803203c830e0fc403103c4c0c0000c00333003d
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 111668567
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4ccccf30fccc03330c0000c003c030cc
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc30fc833e330cf3200f40fd30c80f2
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 175668567
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd0fc403dc0f4fcc0000c003330031
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c33e330c3f2cff40f233c8ff2
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 239668567
noncomputable def c1383tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc4003dcc3c4f0f1fc3c430cc000c4f00c000003000fc03030f1
noncomputable def c1383tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc00c30c300cfb30033c00f303e3c0f8c03ef00c800f20c0fbf03e
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c1383t⟩
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tl.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tr.values = true := by
  decide +kernel
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 15391668587
noncomputable def c1384t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0c338303f3c0f403f1000f400f23c0c430cc000c7f0000000030003c03030f1
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1384t⟩
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384t.values = true := by
  decide +kernel
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 18050868587
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd0fc403dc0f4fcc0000c003330031
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc33f0c3f2cff40f233c8ff2
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 3855668627
noncomputable def c1386tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f3f0fcfc0f030fccc3f0303ccc0f0f000000003000fc000f03c
noncomputable def c1386tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc4f3f130fc7c3f10cfc7c0f100fc700f1c00c400f1303c703f1
noncomputable def c1386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1386tll c1386tlr
noncomputable def c1386trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303cbc0f2c00c800f2c03c8f03dfc0f4303d000f7003dcc0f40032
noncomputable def c1386trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003ff0ce0003f000f0c33b30cec0338c0cef0338f0ce
noncomputable def c1386tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1386trl c1386trr
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1386t⟩
theorem c1386tll_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tll.values = true := by
  decide +kernel
theorem c1386tlr_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tlr.values = true := by
  decide +kernel
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1386tll c1386tlr (by decide +kernel) c1386tll_closed c1386tlr_closed
theorem c1386trl_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386trl.values = true := by
  decide +kernel
theorem c1386trr_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386trr.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1386trl c1386trr (by decide +kernel) c1386trl_closed c1386trr_closed
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 1311668627
noncomputable def c1387tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccf030fc0f303fcc03c0f030c0fc303f000000003000003000cc0
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf338030f003c80cf20c338f03d00cf403f1000c40331000f4f33d
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1387t⟩
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tl.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 3871668627
noncomputable def c1388t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc338030f000f4f03d003c830fc000c7f0000000030003c0f003f1
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1388t⟩
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388t.values = true := by
  decide +kernel
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 7711668627
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3cff003f3003c0f00c00000003000fc0003c00
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c00f20c338f03d000c403f1000f4fc3d
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 8991668627
noncomputable def c1390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f3f3003c0f0fc3c0f003fc00000003000fc0003300
noncomputable def c1390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3f0f400f20c338f03d030c403f1000f40c3d
noncomputable def c1390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1390tl c1390tr
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c1390t⟩
theorem c1390tl_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tl.values = true := by
  decide +kernel
theorem c1390tr_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tr.values = true := by
  decide +kernel
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1390tl c1390tr (by decide +kernel) c1390tl_closed c1390tr_closed
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 14111668627
noncomputable def c1391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fc0f3f3fcc03c0f0f33c0c303f0c0000003000fc0003cc0
noncomputable def c1391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc0cf20c3383cce00cf4f33d00fc4003d3c0f400f2
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1391t⟩
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tl.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tr.values = true := by
  decide +kernel
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 15391668627
noncomputable def c1392t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ce00cfcf03d00fc4003d003c830fc000c7f0000000030003c0f030f1
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1392t⟩
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392t.values = true := by
  decide +kernel
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 16671668627
noncomputable def c1393tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xadeabceef90b7aef3bbe4adea042ef9005b8008ac42dea042ef90b7aaf3bbe4adea0001080002ef3bb9c2dea00010800028111b9c000000004000028000408000abceee72f5b8008aac
noncomputable def c1393tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85e77340006779dcd016f9de76f405ba179dbdbd6e85e76f6f5be779dbd00019d9ca0400000022810000889ca0405be779aec016e85e6bb2f5ba179aecbd6f9de6bb00000008895
noncomputable def c1393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987937479652) c1393tll c1393tlr
noncomputable def c1393trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x27bcef2c8002810b65e2ddfbcef2cab77af3bcb20026bcef2cab77ef3bcb20026042f2c8b77810bcb2adde042f2c80002f3b382bd6e002175400001113820001bcece08b77af3bcb2
noncomputable def c1393trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5be76c7d7bd6f9db1f5c05ba16c7d7000085b265c000676c997bd6e85b1f5c002ef3b65e2debbced978b7aaf3b65eadea042d978002af3b65eadeabced97ab7aef3b65e
noncomputable def c1393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788798682718) c1393trl c1393trr
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24561878485) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xde76bcef3bca1790222042c0040000), (unpackWindows 6 3 5 0x2f5b80b7adea5bd40028000), c1393t⟩
theorem c1393tll_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tll.values = true := by
  decide +kernel
theorem c1393tlr_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tlr.values = true := by
  decide +kernel
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987937479652) c1393tll c1393tlr (by decide +kernel) c1393tll_closed c1393tlr_closed
theorem c1393trl_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393trl.values = true := by
  decide +kernel
theorem c1393trr_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393trr.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788798682718) c1393trl c1393trr (by decide +kernel) c1393trl_closed c1393trr_closed
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24561878485) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 20511668627
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f03cfcff300f03c3ccf3f0c003303f0000000030000c3003cc0
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cce00cfc00f2033c830ce3c0f4033d00cc403f1000f4f33d
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 23071668627
noncomputable def c1395tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfc3c0f0f33c0c3f3f0c0000003000fc003fcc0
noncomputable def c1395tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f033c830ce0f338f33d00fc4003d3c0f400f2
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1395t⟩
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395tl.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395tr.values = true := by
  decide +kernel
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 3887668627
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c4cf1f3c7c3c0000c00f000cfc
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfe303c0f230f7c3dc0c80fe
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 2623668627
noncomputable def c1397tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xbd6f500008aac016f542f3baac016f500000420016f500008aacad6f500008aac000055e771b9c2deb500000420000000000010000005000004080000500111b9cadeb500000420
noncomputable def c1397tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x2deb70010bae4000b7daf3bac4000b70010bae4bd6b70010bae4bd6f5daf3baac000b700008ac4bd6f542f3baac016f5daf3baacad6f5daf3baac000b742f3bac4
noncomputable def c1397tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3051098645707436) c1397tlll c1397tllr
noncomputable def c1397tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x16f5ced79bec000000000228100005ced79bec2deb5ced79becadeb5ced79bec2deb502179becadeb502179becbd6b75e76bae42deb75e76bae40000502179bec016f502179bec
noncomputable def c1397tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x120010bcb5000ae0010bcb5bd6ae0010bcb52deae0010bcb500000000088950000042f3b89500000cee272810000042f3b28100000daf3b28100000daf3b895
noncomputable def c1397tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 35811969) c1397tlrl c1397tlrr
noncomputable def c1397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 787563854564) c1397tll c1397tlr
noncomputable def c1397trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xbd6f542f3b5d5000b742f3b5d5000b7000085d5016f542f3b5d5ad6f542f3b5d5016f5000085d5ad6f5000085d5bd6ae5e76bcb52deae5e76bcb5000125e76bcb5bd6f5000085d5
noncomputable def c1397trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x5ced79dba2deb502179dbaadeb502179dba016f502179dba0000000111382000005e771382ad6f5daf3b5d5bd6f5daf3b5d5000b7daf3b5d50000502179dba
noncomputable def c1397trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25245196203477) c1397trll c1397trlr
noncomputable def c1397trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x2deb75e76b6d6000050010b6de2deb70010b6d6000b75e76b6d6bd6b75e76b6d600000ced79dca000b70010b6d6adeb5ced79dba016f5ced79dba0000002179dcabd6b70010b6d6
noncomputable def c1397trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x16f5ced6d75f00005ced6d75f2deb5ced6d75fadeb5ced6d75f2deb50216d75fadeb50216d75f000000216d91700000ced6d917000050216d75f016f50216d75f
noncomputable def c1397trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23059674846) c1397trrl c1397trrr
noncomputable def c1397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 807822394105274) c1397trl c1397trr
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 748909149365) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0xdaf3b42f3bced79021795e771001115e76b0010b0000800000), (unpackWindows 10 4 5 0x2deb7bd6b7000b7bd6f5ad6f5016f5adeb52deb50000500000), c1397t⟩
theorem c1397tlll_closed : every (GhostNGram.checkLocal c1397M c1397S 3) c1397tlll.values = true := by
  decide +kernel
theorem c1397tllr_closed : every (GhostNGram.checkLocal c1397M c1397S 3) c1397tllr.values = true := by
  decide +kernel
theorem c1397tll_closed : every (GhostNGram.checkLocal c1397M c1397S 3) c1397tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3051098645707436) c1397tlll c1397tllr (by decide +kernel) c1397tlll_closed c1397tllr_closed
theorem c1397tlrl_closed : every (GhostNGram.checkLocal c1397M c1397S 3) c1397tlrl.values = true := by
  decide +kernel
theorem c1397tlrr_closed : every (GhostNGram.checkLocal c1397M c1397S 3) c1397tlrr.values = true := by
  decide +kernel
theorem c1397tlr_closed : every (GhostNGram.checkLocal c1397M c1397S 3) c1397tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 35811969) c1397tlrl c1397tlrr (by decide +kernel) c1397tlrl_closed c1397tlrr_closed
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 3) c1397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 787563854564) c1397tll c1397tlr (by decide +kernel) c1397tll_closed c1397tlr_closed
theorem c1397trll_closed : every (GhostNGram.checkLocal c1397M c1397S 3) c1397trll.values = true := by
  decide +kernel
theorem c1397trlr_closed : every (GhostNGram.checkLocal c1397M c1397S 3) c1397trlr.values = true := by
  decide +kernel
theorem c1397trl_closed : every (GhostNGram.checkLocal c1397M c1397S 3) c1397trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25245196203477) c1397trll c1397trlr (by decide +kernel) c1397trll_closed c1397trlr_closed
theorem c1397trrl_closed : every (GhostNGram.checkLocal c1397M c1397S 3) c1397trrl.values = true := by
  decide +kernel
theorem c1397trrr_closed : every (GhostNGram.checkLocal c1397M c1397S 3) c1397trrr.values = true := by
  decide +kernel
theorem c1397trr_closed : every (GhostNGram.checkLocal c1397M c1397S 3) c1397trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23059674846) c1397trrl c1397trrr (by decide +kernel) c1397trrl_closed c1397trrr_closed
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 3) c1397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 807822394105274) c1397trl c1397trr (by decide +kernel) c1397trl_closed c1397trr_closed
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 3) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 748909149365) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 7743668627
noncomputable def c1398tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0f03f00ffc00f03c0f003fc00000003000fc0000f00
noncomputable def c1398tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cfc3d003c830fe000f4f03d000c40c3100fc40c3d
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c1398t⟩
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398tl.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398tr.values = true := by
  decide +kernel
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 9023668627
noncomputable def c1399tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc4ff3c0c3f03cfc0cf03f3c0000003000fc000f03c
noncomputable def c1399tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c0cf20c3f83cfe03cf4ff3d00fc4003d3c0f400f2
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1399t⟩
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tl.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tr.values = true := by
  decide +kernel
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 14143668627
noncomputable def c1400t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f803ff000f4f03d003c830fc000c7f0000000030003c0f003f1
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1400t⟩
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400t.values = true := by
  decide +kernel
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 16703668627
noncomputable def c1401t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f803ff000f4f03d003c830fc000c7f0000000030003c0f003f1
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1401t⟩
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 2) c1401t.values = true := by
  decide +kernel
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 20543668627
noncomputable def c1402tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f03cfcfff00f03c3fcf3f3c003f03f0000000030000cf003fc0
noncomputable def c1402tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfe00ffc00f2033c830fe3c0f40f3d03cc403f1000f4ff3d
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1402t⟩
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tl.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tr.values = true := by
  decide +kernel
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 21823668627
noncomputable def c1403tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f5d810bcb4cd76042f2d2bbcadafaacaef20022ab0bbcadafaac0176042f2d0b7a8000420de6a00010800028111b9c000000004000028000408000ad7c6e70bbc8008aac
noncomputable def c1403tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22272810000f89ca04002bd6ddcc016eb6beb10002a16ddcc00000008a04b7abd6ddbcde6af5b76f0b7aa16ddbcbd76d7af2d335db5ebcb4de6a85b76f005b8008ac4
noncomputable def c1403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25155255476) c1403tll c1403tlr
noncomputable def c1403trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b5eb6de0176042db9800035f1382aef2b6bd7540000111382000a042db7abbc80085d5016eb6bd75405b80085d5000000222540002daf8952ef20021754bbcadaf5d5
noncomputable def c1403trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2deaf5b5fbf79abd6d7ef2dea85b5fbf79aa16d7ef000af5b5fbc000216d9970000f5b665ef5db5eb6e6cd76042db9805db5eb6e6cd76d7adb98002a16d7ef
noncomputable def c1403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254915217126) c1403trl c1403trr
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 47919745) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x35f10222b6bdeb6a16d6bd6042c0040000), (unpackWindows 10 3 5 0x335ddebb01775de4bbc80b7de6a5bd40028000), c1403t⟩
theorem c1403tll_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403tll.values = true := by
  decide +kernel
theorem c1403tlr_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403tlr.values = true := by
  decide +kernel
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25155255476) c1403tll c1403tlr (by decide +kernel) c1403tll_closed c1403tlr_closed
theorem c1403trl_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403trl.values = true := by
  decide +kernel
theorem c1403trr_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403trr.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254915217126) c1403trl c1403trr (by decide +kernel) c1403trl_closed c1403trr_closed
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 47919745) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 23103668627
noncomputable def c1404tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xde76042f2d0b7dadafcb4bef20022ab33bc8008aac2df6042f2d0002bdb3b9c2dea00010800028111b9c000000004000028000408000ab6cee7379a8000420
noncomputable def c1404tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22810000889ca0405b8008ac4016e85b773005bb5eddcccef285b76f2fbcb5eddbc2df6f6bf2d379dbdafcb4bef285b76f33bcb5eddbc
noncomputable def c1404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3821897710772) c1404tll c1404tlr
noncomputable def c1404trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2df6042db9b79d810b6e6000a042db78002adaf6de000af6bdb7800001113820000b6cce0afbc80085d50000002225405b80085d5cef200217540003db3382
noncomputable def c1404trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2fbcb5ed7efcef2d7b5fbefbca16d7efcef285b5fbc05bb5ed7ef000085b665c00035ed997de76b6bdb98b7dbdaf6e6de76f6bdb9805ba16d7ef
noncomputable def c1404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789650798310) c1404trl c1404trr
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57045633) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1ed9adb30222f6bd6d7b5ed42da042c0040000), (unpackWindows 7 3 5 0x1bcecb7de779bef202dc0028000), c1404t⟩
theorem c1404tll_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tll.values = true := by
  decide +kernel
theorem c1404tlr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tlr.values = true := by
  decide +kernel
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3821897710772) c1404tll c1404tlr (by decide +kernel) c1404tll_closed c1404tlr_closed
theorem c1404trl_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404trl.values = true := by
  decide +kernel
theorem c1404trr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404trr.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789650798310) c1404trl c1404trr (by decide +kernel) c1404trl_closed c1404trr_closed
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57045633) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 3855668647
noncomputable def c1405t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003c30cecc33b0032000f4f03d003c8c0f1000c4f031cc0f000000c003f0000c3f003f1
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c1405t⟩
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405t.values = true := by
  decide +kernel
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 1311668647
noncomputable def c1406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c0f2333833d00f7c3dfcf433133f003103000003000f0033003f1
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1406t⟩
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  decide +kernel
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 2591668647
noncomputable def c1407t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc338030f3c0f403f1000f400f23c0c430fc000c7f0000000030000c0f000f1
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1407t⟩
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407t.values = true := by
  decide +kernel
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 3871668647
noncomputable def c1408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc3d03c8cce00c43f10000c0033f003d
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1408t⟩
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  decide +kernel
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 7711668647
noncomputable def c1409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333830ff0f7f3d03c80310fc4f000000c0033f003d
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1409t⟩
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  decide +kernel
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 8991668647
noncomputable def c1410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333830ff0f7f3d03c80310fc4f000000c0033f003d
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1410t⟩
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  decide +kernel
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 10271668647
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfc000c43c3cff300303c0c3f3fc00fcc03f0000000030000f003f0c0
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cce00c3c00f23ccf40c320c338003d3c0f400f13f0c4f33100fc4fc3d
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 14111668647
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333833ffcf7c3d0cf40f20fc4cfc00c4f000000c00330003d
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 15391668647
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f1fc3c40031fc0c430f13c0f3f03c000003000fc00030fc
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff0ce00cfc333f003c830ce000f4f03dfc0f4f0ce
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 16671668647
noncomputable def c1414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc403df0f4ffc0000c0033f0031
noncomputable def c1414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce3f383f2fff40f233c8ff2
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1414t⟩
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tl.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tr.values = true := by
  decide +kernel
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 20511668647
noncomputable def c1415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0f2333833d00f7c3dfcf433133f003103000003000f0033003f1
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1415t⟩
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  decide +kernel
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 23071668647
noncomputable def c1416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333833ff0f7f3d03c80310fc4f000000c0033f003d
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1416t⟩
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  decide +kernel
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 3887668647
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7c3133c7cf1f0f0cfc0000c00f000031
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfe303c0f230f7c3dc0c80fe
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 2623668647
noncomputable def c1418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f43f100f4ffc0000c0033f0031
noncomputable def c1418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfe3ff80f2f3f43fdfff43f2
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1418t⟩
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tl.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tr.values = true := by
  decide +kernel
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 7743668647
noncomputable def c1419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4ffc00c4f000000c000c00cfc
noncomputable def c1419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfe3ffbffdf0f7f3df3f40f2
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1419t⟩
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tl.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tr.values = true := by
  decide +kernel
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 9023668647
noncomputable def c1420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffc00c43313300fc00000c003c00cfc
noncomputable def c1420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03c8cfe3ffbcfdf0f433dfcf7ffd
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1420t⟩
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tl.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tr.values = true := by
  decide +kernel
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 10303668647
noncomputable def c1421tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb3b8111aacbd6e0446ab2f5bb96eaac2cef15baab2f5bc56eaac000ae5ba670002c56e99c000000004000028000408000a0436670b3bb96eaac
noncomputable def c1421tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadea88aeee6b7aadcbbb9016688aeee677aa22bbb9016600222d4059adcbbb90000869ca040002dc728100000021a5677aadcbbb9
noncomputable def c1421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1421tll c1421tlr
noncomputable def c1421trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2cef15b975800281115ce2ceee5b975af5bb96e5d6000115b8e08002b96e5ceadea0022314000010d3820000e5b8e08002c56e5ce
noncomputable def c1421trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadea88add7eb7aadcb75f016688add7e77aa22b75f000088adc5c059adcb75f2cee044575af5b81115d60000b72dc5e77aadcb75f
noncomputable def c1421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254450054614) c1421trl c1421trr
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2712942971077) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x22315b9cb7010d4456b72c0040000), (unpackWindows 7 3 5 0x17adcb3bd6f59dea02cc0028000), c1421t⟩
theorem c1421tll_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tll.values = true := by
  decide +kernel
theorem c1421tlr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tlr.values = true := by
  decide +kernel
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1421tll c1421tlr (by decide +kernel) c1421tll_closed c1421tlr_closed
theorem c1421trl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trl.values = true := by
  decide +kernel
theorem c1421trr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trr.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254450054614) c1421trl c1421trr (by decide +kernel) c1421trl_closed c1421trr_closed
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2712942971077) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 14143668647
noncomputable def c1422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3d03c8cfe00c43f10000c0033f003d
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1422t⟩
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  decide +kernel
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 16703668647
noncomputable def c1423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3d03c8cfe00c43f10000c0033f003d
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1423t⟩
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  decide +kernel
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 20543668647
noncomputable def c1424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4cfc3ff003133003c00000c003c00fc0
noncomputable def c1424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0f233f8ffefcf7cfd00f7c3d0cf7ffd
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1424t⟩
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tl.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tr.values = true := by
  decide +kernel
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 21823668647
noncomputable def c1425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83ff03cbcfdfff4cfe00f40310fc4cfc0000c003ff3c3d
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1425t⟩
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  decide +kernel
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 23103668647
noncomputable def c1426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33f8ffe03cbcfdfff43f200f40310fc4cfc0000c003ff3c3d
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1426t⟩
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  decide +kernel
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 143668667
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc7003100fc703f1cc3f3f0fc0000030000c3f00031
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c003f03c8f00efc03800f2fcfc4003dc00f700f2
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 271668667
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f13cfc7003100fc703f1cc3f3f0fc0000030000c3f00031
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000ff00e0000f0003c03cbc0f2000f7003d003c8f00e
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 911668667
noncomputable def c1429t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cff0333c03bc033cc0cc03f1000f430fc000003000000c400f2
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1429t⟩
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429t.values = true := by
  decide +kernel
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 2591668667
noncomputable def c1430tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a0400021a72819aa60436350aa9b6ad8d49aa6dab6350aa980004209aa60001080002810d89c000000004000028000408000adab6270aa9810d8d4
noncomputable def c1430tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5500086cd54d40021b3553521b59b9015556d66e553555b59b9015400226e553500089b900000021a5400021b5695000156d5a5405521b59b9
noncomputable def c1430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89813633) c1430tll c1430tlr
noncomputable def c1430trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa9b6adaaa9aa6dab6aa8aa9810daaa9aa60436aa8002b6adaaa00000434e0800036ad38254d486d5b3405555b56cd54d556d5b34002810daaa
noncomputable def c1430trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa9b6ae5479aa6dab951caa9810e5479aa6043951c002b6ae547016356d5cd9538d5b573654e20021cd8058a1b573654e286d5cd8002810e547
noncomputable def c1430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23756572470) c1430trl c1430trr
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22852359885) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2adaa1b56d5a04340040000), (unpackWindows 6 3 5 0x26a9955354d402a80028000), c1430t⟩
theorem c1430tll_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430tll.values = true := by
  decide +kernel
theorem c1430tlr_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430tlr.values = true := by
  decide +kernel
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89813633) c1430tll c1430tlr (by decide +kernel) c1430tll_closed c1430tlr_closed
theorem c1430trl_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430trl.values = true := by
  decide +kernel
theorem c1430trr_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430trr.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23756572470) c1430trl c1430trr (by decide +kernel) c1430trl_closed c1430trr_closed
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22852359885) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 3871668667
noncomputable def c1431tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc430f10cff0f3fcfcff030fc3c3f0f03c000003000fc0f3f0fc
noncomputable def c1431tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f7f0fd3ffc7fff1000f7f3f103fc433f1fc3c403f13cfc43ff1
noncomputable def c1431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1431tll c1431tlr
noncomputable def c1431trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33bf0cef0fc8f00efc03bc0f200fc800f2f00cbf032303c8c3f2
noncomputable def c1431trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc3fff0ffcc3c0f0f0fc3ff00f0cc3c300f3cf3bf3ce3c03cf30f
noncomputable def c1431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1431trl c1431trr
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1431t⟩
theorem c1431tll_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tll.values = true := by
  decide +kernel
theorem c1431tlr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tlr.values = true := by
  decide +kernel
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1431tll c1431tlr (by decide +kernel) c1431tll_closed c1431tlr_closed
theorem c1431trl_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431trl.values = true := by
  decide +kernel
theorem c1431trr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431trr.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1431trl c1431trr (by decide +kernel) c1431trl_closed c1431trr_closed
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 7711668667
noncomputable def c1432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40310fc403d00f0cfc0000c003c00ffc
noncomputable def c1432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ff33bfce303fc0e3cc80f20fcbf0e
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1432t⟩
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tl.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tr.values = true := by
  decide +kernel
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 8991668667
noncomputable def c1433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f40f2f0380310000c0033f03f1
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1433t⟩
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  decide +kernel
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 15391668667
noncomputable def c1434tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf031fc0c4f0fcfc3f000313c0f3f03c000003000fc00030fc
noncomputable def c1434tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f4003d3c0f7f03d0cfc4f3f13c3c7f0f100fc7f3f1
noncomputable def c1434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1434tll c1434tlr
noncomputable def c1434trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3bf0ce0cf38f3cefc03830cefc0c800f23c038f0ce
noncomputable def c1434trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcfc0f3f0fcfcff3f0ccfcf33f3c0fff03f00cfff33f
noncomputable def c1434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c1434trl c1434trr
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1434t⟩
theorem c1434tll_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tll.values = true := by
  decide +kernel
theorem c1434tlr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tlr.values = true := by
  decide +kernel
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1434tll c1434tlr (by decide +kernel) c1434tll_closed c1434tlr_closed
theorem c1434trl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trl.values = true := by
  decide +kernel
theorem c1434trr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trr.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c1434trl c1434trr (by decide +kernel) c1434trl_closed c1434trr_closed
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 20511668667
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33103f0cfc00c40c00000c003c00cc0
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3c3bf0e00fcc0e00f433d03cbc0e
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 21791668667
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40310fc4cfc0000c003c00ffc
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfffce30fff0e03c83f2f03bcce
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 303668667
noncomputable def c1437tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f13cfc7003100fc703f1cc3f3f0fc0000030000c3f00031
noncomputable def c1437tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c003fc00ff03e0000f0003c03cbc0f2000f7003d003c8f03e
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1437t⟩
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437tl.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437tr.values = true := by
  decide +kernel
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 559668667
noncomputable def c1438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0f230fbc3e00c43f10000c0033f003d
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1438t⟩
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  decide +kernel
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 943668667
noncomputable def c1439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300f40f2f0f80310000c0033f03f1
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1439t⟩
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  decide +kernel
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 1071668667
noncomputable def c1440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc03d03cbc3ef3f00310000c0033f03f1
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1440t⟩
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  decide +kernel
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 1343668667
noncomputable def c1441tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15cb6f73337b70007ccc015c0023331ce7000bccc000adec6a70bb70007ccc000000004000028000408000a0446a71db70007ccc
noncomputable def c1441tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a04bbd80edaf476f603b6bd37bd80edaf42bb603b6bd1ced80edaf4db9c0003370ae7016dcdc017603b6bd36ed80edaf4
noncomputable def c1441tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986153942236) c1441tlll c1441tllr
noncomputable def c1441tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x76dc76f76e5ce71dbddb9db9c76f76e4bb71dbddb9000a76f76e40571dbddb90001d89ca0400000088950000b6f6254ae71dbddb9
noncomputable def c1441tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ce700076e576f676f76e77bd9dbddb92b9c001db976ed9dbddb9017676f76e4aed9dbddb973b676f76e4bbd9dbddb9
noncomputable def c1441tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3828726095289) c1441tlrl c1441tlrr
noncomputable def c1441tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 35811969) c1441tll c1441tlr
noncomputable def c1441trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdeea001e6d9cec8000bae2eea001e6d9dba80079b60000dec4e0b6ec8000b9e015c002db95cec800038200000444e08aec80005a2
noncomputable def c1441trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a80089c676dc03b7aeb7b700edeba000a05b7aeb6e700edeba015c03b7ae8ae700edeba739c03b7ae8bb700edeba
noncomputable def c1441trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1987630381494) c1441trll c1441trlr
noncomputable def c1441trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadecdd5ddbd80f3757def603cdd5c002811375773b603cdd5f6ed80f37572bb205b6fd805d80f37572bb603cdd5cbbd80f3757
noncomputable def c1441trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x572db77672edc005dd9ddb70017767dedc005dd9dce70017767739c05cdd9f6e701737672b9c005dd9f6e70017767
noncomputable def c1441trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749204879207) c1441trrl c1441trrr
noncomputable def c1441tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24341371334) c1441trl c1441trr
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3772860364517) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2dbd6f6204440b680ed001600200038000), (unpackWindows 16 3 5 0xdef6edecbbdeddb73b6576c05def6e76dc5dbb6e739ce2b9c02b80028000), c1441t⟩
theorem c1441tlll_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441tlll.values = true := by
  decide +kernel
theorem c1441tllr_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441tllr.values = true := by
  decide +kernel
theorem c1441tll_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986153942236) c1441tlll c1441tllr (by decide +kernel) c1441tlll_closed c1441tllr_closed
theorem c1441tlrl_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441tlrl.values = true := by
  decide +kernel
theorem c1441tlrr_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441tlrr.values = true := by
  decide +kernel
theorem c1441tlr_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3828726095289) c1441tlrl c1441tlrr (by decide +kernel) c1441tlrl_closed c1441tlrr_closed
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 35811969) c1441tll c1441tlr (by decide +kernel) c1441tll_closed c1441tlr_closed
theorem c1441trll_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441trll.values = true := by
  decide +kernel
theorem c1441trlr_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441trlr.values = true := by
  decide +kernel
theorem c1441trl_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1987630381494) c1441trll c1441trlr (by decide +kernel) c1441trll_closed c1441trlr_closed
theorem c1441trrl_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441trrl.values = true := by
  decide +kernel
theorem c1441trrr_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441trrr.values = true := by
  decide +kernel
theorem c1441trr_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749204879207) c1441trrl c1441trrr (by decide +kernel) c1441trrl_closed c1441trrr_closed
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24341371334) c1441trl c1441trr (by decide +kernel) c1441trl_closed c1441trr_closed
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3772860364517) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 2623668667
noncomputable def c1442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff403dc0f70fd3ff00310000c0033f03f1
noncomputable def c1442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3fbffe333cff203c8cf20fcbc3e
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1442t⟩
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tl.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tr.values = true := by
  decide +kernel
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 7743668667
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd00c43f100f4cfc0000c000cf0ffc
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fffe333fc3e33c83f23fcbcfe
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 9023668667
noncomputable def c1444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf8ccf0cf40f2f0f80310fc4f000000c0033f003d
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1444t⟩
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  decide +kernel
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 14143668667
noncomputable def c1445tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0f0fcfc3f3f03c0000030003c0f030fc
noncomputable def c1445tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cbf0fdfc0c8003dfcff0003100fc4f0fd
noncomputable def c1445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c1445tll c1445tlr
noncomputable def c1445tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffff3ff0cffcf3ff03ffcf0fffcff830ff0cffbf03e3c3fbf0fe3cffbf0ff
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1445t⟩
theorem c1445tll_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tll.values = true := by
  decide +kernel
theorem c1445tlr_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tlr.values = true := by
  decide +kernel
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c1445tll c1445tlr (by decide +kernel) c1445tll_closed c1445tlr_closed
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tr.values = true := by
  decide +kernel
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 16703668667
noncomputable def c1446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff00f40f2f0f80310000c0033f03f1
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1446t⟩
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  decide +kernel
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 20543668667
noncomputable def c1447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc43f10ff0ffc00c43c03f00f000000c003300cfc
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcffefff8cfffcf8cfe0cf40f2f0fbcfe
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1447t⟩
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tl.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 21823668667
noncomputable def c1448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffff8cfff0f80f20fcbcfe00f40310fc4cfc0000c003ff03fd
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1448t⟩
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  decide +kernel
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part048
