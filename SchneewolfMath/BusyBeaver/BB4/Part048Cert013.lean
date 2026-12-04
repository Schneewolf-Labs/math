import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part048
noncomputable def c1294M : Machine 4 := unpackMachine4 543668467
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c40031003c430f13c033f00c0000030000c03030cc
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c000e300380003300cbc03200fc4003d000c800f2
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 735668467
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13300ccc00c4f000000c00f003f00
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0ce30cf00e30f433d03cb30e
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 863668467
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c80f233f43fd3ff40310fc4ccc0000c003f3003d
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccc3cecf38c33ffcb00ef3c83f23fcb0ce
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 927668467
noncomputable def c1297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0f2c038c3300c43f10000c00333003d
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1297t⟩
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  decide +kernel
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 1055668467
noncomputable def c1298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310330ccc00c40c00000c003c00cc0
noncomputable def c1298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c3b30e00cc00e00f433d03cb00e
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1298t⟩
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tl.values = true := by
  decide +kernel
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tr.values = true := by
  decide +kernel
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 1119668467
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40310fc4ccc0000c003c00fcc
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3ce30cf30e03c83f2c03b0ce
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 1183668467
noncomputable def c1300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc330ccf30e03cb00e03380310fc4f000000c00333003d
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1300t⟩
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  decide +kernel
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 239668467
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c400310c3c7f00c0000030003c03030cc
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00c00f2300f8c032fc3c403f1000f7c032
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 303668467
noncomputable def c1302tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc733f130fc403f1c0fc7c3f1000c4f0ccfc33030cc000003000cc3330031
noncomputable def c1302tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc003cc00c0003300fbc03ec000f00f2303cb003dfcfc4003d003cbc0f2
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1302t⟩
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tl.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tr.values = true := by
  decide +kernel
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 431668467
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c430cc000c4c0f1cc030f00c00000300030033f00c
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00fc032003c8c03e000f700323c3c7f0f100fc4c032
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 559668467
noncomputable def c1304t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33003000f400f2300f800310000030000c33003f1
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1304t⟩
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304t.values = true := by
  decide +kernel
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 943668467
noncomputable def c1305t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0cc00f2300fb3033000c403f10000030000c330003d
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c1305t⟩
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305t.values = true := by
  decide +kernel
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 1071668467
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fc703f130fc70031fc330003100fc730ccf033030ccc033000000c00000cc30330f0cc
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33033f00f83033c00fbc0f2000f8c03ec03cb003d003cbf3f1ccfc4f3f1000f4c0f2
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 191668467
noncomputable def c1307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff403dc0f70fd3f300310000c0033303f1
noncomputable def c1307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c3fb3fe330cff203c8cf20fcb03e
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1307t⟩
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tl.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tr.values = true := by
  decide +kernel
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 447668467
noncomputable def c1308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330c03d03cb03e33300310000c000c303f1
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1308t⟩
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  decide +kernel
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 511668467
noncomputable def c1309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf8cc30cf40f2c0f80310fc4f000000c00333003d
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1309t⟩
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  decide +kernel
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 1087668467
noncomputable def c1310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc43f10f30fcc00c43c03f00f000000c003300ccc
noncomputable def c1310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fcc3fecff8cf3ccf80fe0cf40f2c0fb0fe
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1310t⟩
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tl.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tr.values = true := by
  decide +kernel
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 1151668467
noncomputable def c1311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cff8cf3c0f80f20fcb0fe00f40310fc4ccc0000c003f303fd
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  decide +kernel
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 1215668467
noncomputable def c1312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3fec0fb0fecff80f20fc403d3f300003000ccc00c43f2
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1312t⟩
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  decide +kernel
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 1282868487
noncomputable def c1313tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c260001081d0700004209c1c0001080002b56d81c000000004000028000408000a0436070b070000420
noncomputable def c1313tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c1cd5b60b1d09810d82c9c2604360b2707010d82c9c260001080b07010d82c741c04360b0b09810d82c
noncomputable def c1313tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1995414963232) c1313tlll c1313tllr
noncomputable def c1313tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x21a5400021a72810000b69ca06709b56d82c9c1cd5b60b0b09b56d82c7426d5b60b00000002281
noncomputable def c1313tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x160b6ae6e60e821ab9b984e086ae6e613800089b90000b6ada5405800089b983a000226e405821ab9b9
noncomputable def c1313tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 35305109) c1313tlrl c1313tlrr
noncomputable def c1313tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1994799896620) c1313tll c1313tlr
noncomputable def c1313trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x160b6adb360e821ab6cd84e086adb3613800086cd84e0b6ae6e405800086cd83a00021b3405821ab6cd
noncomputable def c1313trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c260435709d07010d5c29c1c0435708002810d5c284e0b6adb34000010d3820000d5b4e08b07010d5c2
noncomputable def c1313trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2261348169421) c1313trll c1313trlr
noncomputable def c1313trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9c26d5b5708b09b56d5c27426d5b5709d07356d5c29c260435708002b56d5c22c1cd5b570a707356d5c2
noncomputable def c1313trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x84e0b6adcdc0582dab73783a0b6adcde0e821ab73783a00021cde1380008737016086adcde13821ab737
noncomputable def c1313trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23622354743) c1313trrl c1313trrr
noncomputable def c1313tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1995416065474) c1313trl c1313trr
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2261348170169) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ab6810d5b5686ac0040000), (unpackWindows 11 3 5 0x1384dd09961384e107400584e0e741c58380028000), c1313t⟩
theorem c1313tlll_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tlll.values = true := by
  decide +kernel
theorem c1313tllr_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tllr.values = true := by
  decide +kernel
theorem c1313tll_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1995414963232) c1313tlll c1313tllr (by decide +kernel) c1313tlll_closed c1313tllr_closed
theorem c1313tlrl_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tlrl.values = true := by
  decide +kernel
theorem c1313tlrr_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tlrr.values = true := by
  decide +kernel
theorem c1313tlr_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 35305109) c1313tlrl c1313tlrr (by decide +kernel) c1313tlrl_closed c1313tlrr_closed
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1994799896620) c1313tll c1313tlr (by decide +kernel) c1313tll_closed c1313tlr_closed
theorem c1313trll_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313trll.values = true := by
  decide +kernel
theorem c1313trlr_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313trlr.values = true := by
  decide +kernel
theorem c1313trl_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2261348169421) c1313trll c1313trlr (by decide +kernel) c1313trll_closed c1313trlr_closed
theorem c1313trrl_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313trrl.values = true := by
  decide +kernel
theorem c1313trrr_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313trrr.values = true := by
  decide +kernel
theorem c1313trr_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23622354743) c1313trrl c1313trrr (by decide +kernel) c1313trrl_closed c1313trrr_closed
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1995416065474) c1313trl c1313trr (by decide +kernel) c1313trl_closed c1313trr_closed
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2261348170169) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 2562868487
noncomputable def c1314tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc7c3f1c00c403f1c0fc4f0ccfc33030cc000003000cc3300031
noncomputable def c1314tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003f00f2303cbc0f2000f7003dccfc4f3f1fcfc400f2
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1314t⟩
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tl.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tr.values = true := by
  decide +kernel
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 3970868487
noncomputable def c1315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc4c3f1f03c70031303c403f1fc33330cc3c333300c0000030000c3300031
noncomputable def c1315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003fc00ff03cb00f2303c8c003c00c8003dc00f4f3f10cfc733f1fcfc400f2
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1315t⟩
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tl.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tr.values = true := by
  decide +kernel
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 4034868487
noncomputable def c1316t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3000cc00f000f70032003c80031303c7300c0000030000c33003f1
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1316t⟩
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316t.values = true := by
  decide +kernel
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 4098868487
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f1c0fc4c3f1f03c70031303c403f1fc33330cc3c333300c0000030000c3300031
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00f3000cc00f0000cc0f2f03cb0003003cb003dc00cbf3f1ccfc4f3f1000f700f2
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 4418868487
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f1000c400f1303c7300c0000030000c03030cc
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003f30030003cc003000cb0032003c83003
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 4738868487
noncomputable def c1319t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00f3c0cff033300cf0032003cb303300fc40031303c7300c0000030000c330003d
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c1319t⟩
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319t.values = true := by
  decide +kernel
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 4930868487
noncomputable def c1320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f10c3300031303c4f00c000003000cc033f00c
noncomputable def c1320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f003c8c033f00cc003d3c3c7f0f100fc70032
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c1320t⟩
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tl.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tr.values = true := by
  decide +kernel
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 5186868487
noncomputable def c1321tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc7c3f1c00c403f1c0fc4f0ccfc33030cc000003000cc3300031
noncomputable def c1321tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003fc00f303cbc0f2c000f003d003cbf3f1ccfc4f3f1000f700f2
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1321t⟩
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tl.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tr.values = true := by
  decide +kernel
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 5250868487
noncomputable def c1322tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc7c3f1c00c403f1c0fc4f0ccfc33030cc000003000cc3300031
noncomputable def c1322tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003fc00f303cbc0f2c000f003d003cbf3f1ccfc4f3f1000f700f2
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1322t⟩
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tl.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tr.values = true := by
  decide +kernel
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 5314868487
noncomputable def c1323tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33330cc3c333300c0000030000c03030cc
noncomputable def c1323tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc403f1c0fc4c0f1c00c400f1c03c7c0f1
noncomputable def c1323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1323tll c1323tlr
noncomputable def c1323tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf003cc0033003fc0f2c03c8c0f2c000f0032c00f40032fcfc433f1ccfc4f3f1000f400f2
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1323t⟩
theorem c1323tll_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tll.values = true := by
  decide +kernel
theorem c1323tlr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tlr.values = true := by
  decide +kernel
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1323tll c1323tlr (by decide +kernel) c1323tll_closed c1323tlr_closed
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tr.values = true := by
  decide +kernel
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 5570868487
noncomputable def c1324tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x214cbdaf96c2cb20b3e5b214c8000b282cb2f6be5b332cbdaf96c000af6be470b2c8000b28000000004000028000408000a043e47332c8000b28
noncomputable def c1324tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa664002b30400059ed7950164002b306599000acc10000d79ca04000000879585320b3e5b000000022810000879ca0400035ed795
noncomputable def c1324tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3516641638764) c1324tlll c1324tllr
noncomputable def c1324tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x942967ef30405959fbcc1966567ef30699959fbcc1a664d7ef30650a35fbcc1a428002b30405935fbcc19664d7ef30690a35fbcc1
noncomputable def c1324tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa42967b5f9659959ed7e5a66567b5f9650a59ed7e59428d7b5f9690a35ed7e50164d7b5f9659935ed7e5a664d7b5f9405959ed7e5
noncomputable def c1324tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2820277255361) c1324tlrl c1324tlrr
noncomputable def c1324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2545305038017) c1324tll c1324tlr
noncomputable def c1324trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x214cbdaf6ca000a0b3db28002bdaf6ca2cb2f6bdb2b32cbdaf6caa4280059f94000010f38296640059f9699900167e594280059f940003daf382
noncomputable def c1324trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ca0f6be8df32802cfdd285200b3f748b280000523cca0f6bf74a1483dafdd2ccb20b3db2a14c82cf6ca2ca0f6bf748b2802cfdd2
noncomputable def c1324trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 767862568650) c1324trll c1324trlr
noncomputable def c1324trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa428d7b60fe59935ed83fa664d7b60fe50a35ed83f85200b3e8dc059000883f8520f6be8dcb2802cfa37cca00b3e8dc05935ed83f
noncomputable def c1324trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8520000156e50a001683fa428005a0ff328000055ba42967b60fe599001683f966567b60fe99959ed83f942967b60fe999001683f
noncomputable def c1324trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23985051711) c1324trrl c1324trrr
noncomputable def c1324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3515495414327) c1324trl c1324trr
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23890847717) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2c0b3ded7810fb3dad7b40040000), (unpackWindows 13 3 5 0x4299ccb2596690a4a14a6652cc80594290cca059400028000), c1324t⟩
theorem c1324tlll_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tlll.values = true := by
  decide +kernel
theorem c1324tllr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tllr.values = true := by
  decide +kernel
theorem c1324tll_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3516641638764) c1324tlll c1324tllr (by decide +kernel) c1324tlll_closed c1324tllr_closed
theorem c1324tlrl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tlrl.values = true := by
  decide +kernel
theorem c1324tlrr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tlrr.values = true := by
  decide +kernel
theorem c1324tlr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2820277255361) c1324tlrl c1324tlrr (by decide +kernel) c1324tlrl_closed c1324tlrr_closed
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2545305038017) c1324tll c1324tlr (by decide +kernel) c1324tll_closed c1324tlr_closed
theorem c1324trll_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trll.values = true := by
  decide +kernel
theorem c1324trlr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trlr.values = true := by
  decide +kernel
theorem c1324trl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 767862568650) c1324trll c1324trlr (by decide +kernel) c1324trll_closed c1324trlr_closed
theorem c1324trrl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trrl.values = true := by
  decide +kernel
theorem c1324trrr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trrr.values = true := by
  decide +kernel
theorem c1324trr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23985051711) c1324trrl c1324trrr (by decide +kernel) c1324trrl_closed c1324trrr_closed
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3515495414327) c1324trl c1324trr (by decide +kernel) c1324trl_closed c1324trr_closed
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23890847717) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 5826868487
noncomputable def c1325tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc7c3f1c00c403f1c0fc4f0ccfc33030cc000003000cc3300031
noncomputable def c1325tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003fc00f303cbc0f2c00cf003d003cbf3f1ccfc4f3f1000f700f2
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1325t⟩
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tl.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tr.values = true := by
  decide +kernel
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 5954868487
noncomputable def c1326tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc70031ccf30f3ccfcf30f0ccfc33030cc000003000cc33033cc
noncomputable def c1326tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff1f3fc7f3f103fc70ff10cfc733f1c0fc4c3f1f0fc4f3f1
noncomputable def c1326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1326tll c1326tlr
noncomputable def c1326trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f2303cb00fd0c0c800f2000f7003dcffc4fff1fffc400fd
noncomputable def c1326trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cff033f000f3003fc00ff0fc8003300fcb03f230fcb0033
noncomputable def c1326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1326trl c1326trr
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1326t⟩
theorem c1326tll_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tll.values = true := by
  decide +kernel
theorem c1326tlr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tlr.values = true := by
  decide +kernel
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1326tll c1326tlr (by decide +kernel) c1326tll_closed c1326tlr_closed
theorem c1326trl_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326trl.values = true := by
  decide +kernel
theorem c1326trr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326trr.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1326trl c1326trr (by decide +kernel) c1326trl_closed c1326trr_closed
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 6274868487
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc4003100fc4f0cc0000030000c333f0cc
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003f00333003cc0f2fcfc4003d003cbc0f2
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 7682868487
noncomputable def c1328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c03d03c80310000c0033303f1
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1328t⟩
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  decide +kernel
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 8969268487
noncomputable def c1329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33b00f00f4c3d03c803130c7c000000c0033303f1
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1329t⟩
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  decide +kernel
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 8975668487
noncomputable def c1330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03c0f200f4c3d033803130c7c000000c0033303f1
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1330t⟩
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  decide +kernel
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 8982068487
noncomputable def c1331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3c0cec03cc3d0fc403d03c8031fc00ccc0c000003003c003c00c31
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1331t⟩
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  decide +kernel
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 8985268487
noncomputable def c1332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc313300ccc00c4f000000c00f003f00
noncomputable def c1332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3c0cec03c33d0fc403d30f40f2
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1332t⟩
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tl.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tr.values = true := by
  decide +kernel
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 9001268487
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb00f00f4c3d03c803130c7c000000c0033303f1
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 9004468487
noncomputable def c1334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfd0fc403d30f403130c7c000000c003333c31
noncomputable def c1334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec03fcfe0ff8ffef0f80fef0c80f230f8cfe
noncomputable def c1334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1334tl c1334tr
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1334t⟩
theorem c1334tl_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tl.values = true := by
  decide +kernel
theorem c1334tr_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tr.values = true := by
  decide +kernel
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1334tl c1334tr (by decide +kernel) c1334tl_closed c1334tr_closed
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 9007668487
noncomputable def c1335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300f303c0f200f4c3d03f803130c7c000000c0033303f1
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1335t⟩
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  decide +kernel
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 9014068487
noncomputable def c1336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcc00c7fc00f00fc03333f003303c000000c003c03cc0
noncomputable def c1336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f03c80fecc3cc3d0cf43f10cc4f3100f4f3d
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1336t⟩
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tl.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tr.values = true := by
  decide +kernel
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 9017268487
noncomputable def c1337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb00f00f4c3d03c803130c7c000000c0033303f1
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1337t⟩
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  decide +kernel
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 9020468487
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c7fc03330fcc3c03f000000c00f003cc0
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3c0fec03f30f3cf40f20fc403d30f43f2
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 10242868487
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40310fc4ccc0000c003c00fcc
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33c3f230c8f3203cb00f
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 11650868487
noncomputable def c1340tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a0400021a7281aaaa0436130aaab66d84caaaad9b6130aaa8000420aaaa0001080002810d81c000000004000028000408000ad9b6070aaa810d84c
noncomputable def c1340tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5500086d555540021b5555521b3ab9015536ceae55554db3ab901540022ae55550008ab900000021a5400021b3695000136cda5405521b3ab9
noncomputable def c1340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81425025) c1340tll c1340tlr
noncomputable def c1340trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaaab66d9aaaaaad9b66a8aaa810d9aaaaaa04366a8002b66d9aa00000434e08000366d382555486cdb540554db36d5555536cdb54002810d9aa
noncomputable def c1340trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaaab66e543aaaad9b950caaa810e543aaaa043950c002b66e543016136cdcdd5584db373755600021cdc05821b3737556086cdcdc002810e543
noncomputable def c1340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23622354743) c1340trl c1340trr
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22852351701) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d9a1b36cda04340040000), (unpackWindows 6 3 5 0x2aaa9555555402a80028000), c1340t⟩
theorem c1340tll_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tll.values = true := by
  decide +kernel
theorem c1340tlr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tlr.values = true := by
  decide +kernel
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81425025) c1340tll c1340tlr (by decide +kernel) c1340tll_closed c1340tlr_closed
theorem c1340trl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trl.values = true := by
  decide +kernel
theorem c1340trr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trr.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23622354743) c1340trl c1340trr (by decide +kernel) c1340trl_closed c1340trr_closed
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22852351701) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 11714868487
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c4c0f1f03c430f13c03030cc000003000cc0300031
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00ff000c3003cc00c00f2000f70032300c8c003
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 11906868487
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03c03c03d03c800333300310000c0000303f1
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 11970868487
noncomputable def c1343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00f40f2300c0310000c0033303f1
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1343t⟩
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  decide +kernel
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 12546868487
noncomputable def c1344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310330ccc00c40c00000c003c00cc0
noncomputable def c1344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f003f00f0c3c03300f433d03c8c33
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1344t⟩
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tl.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tr.values = true := by
  decide +kernel
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 12610868487
noncomputable def c1345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40310fc4ccc0000c003c00fcc
noncomputable def c1345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33cf3303c83f230cf00f
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1345t⟩
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tl.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tr.values = true := by
  decide +kernel
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 14082868487
noncomputable def c1346tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb07cd7382c7c1e0001080b07811382c7c1e044e0b0002cd6d81c000000004000028000408000a0436070b078000420
noncomputable def c1346tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x83e000226f40002e6b695016000226f4000000869500000008a0400021a72810000b69ca04000226b695
noncomputable def c1346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2132398258220) c1346tll c1346tlr
noncomputable def c1346trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c1e044d70800281135c22c1e044d708000010d38283e089ae6f40582e6b9bd83e0b9ae6f40004d6d382
noncomputable def c1346trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x83e0b9adf3e0f800087cf83e089adf3c058226b7b72c1f35cd709f07cd735c201600021edc0582e6b7b7
noncomputable def c1346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752301506) c1346trl c1346trr
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23658412477) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9ae6044e6b6810d5cd689ac0040000), (unpackWindows 6 3 5 0x20f800b07c1e583c0028000), c1346t⟩
theorem c1346tll_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tll.values = true := by
  decide +kernel
theorem c1346tlr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tlr.values = true := by
  decide +kernel
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2132398258220) c1346tll c1346tlr (by decide +kernel) c1346tll_closed c1346tlr_closed
theorem c1346trl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346trl.values = true := by
  decide +kernel
theorem c1346trr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346trr.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752301506) c1346trl c1346trr (by decide +kernel) c1346trl_closed c1346trr_closed
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23658412477) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 15369268487
noncomputable def c1347tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc310fc7fcc00c70313333ccc0000c00f000fcc
noncomputable def c1347tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fdc3f4cfdc0f4c3d3fc7ff100f7c3d
noncomputable def c1347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1347tll c1347tlr
noncomputable def c1347trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c3c8cf23ff7ffd03cbcf2
noncomputable def c1347trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffffcec0ff0ff0f3b3cec338ccef338fce
noncomputable def c1347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1347trl c1347trr
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1347t⟩
theorem c1347tll_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tll.values = true := by
  decide +kernel
theorem c1347tlr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tlr.values = true := by
  decide +kernel
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1347tll c1347tlr (by decide +kernel) c1347tll_closed c1347tlr_closed
theorem c1347trl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347trl.values = true := by
  decide +kernel
theorem c1347trr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347trr.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1347trl c1347trr (by decide +kernel) c1347trl_closed c1347trr_closed
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 15375668487
noncomputable def c1348tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc310fc7fcc00c70313333ccc0000c00f000fcc
noncomputable def c1348tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfd0ff73fdc0f4c3d3fc7ff100f7c3d
noncomputable def c1348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1348tll c1348tlr
noncomputable def c1348trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ce3338ff2ffc80cef3c83f203cb0f233cb3f2
noncomputable def c1348trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffff3803f0f3b3ce3f3b03f
noncomputable def c1348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1348trl c1348trr
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1348t⟩
theorem c1348tll_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tll.values = true := by
  decide +kernel
theorem c1348tlr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tlr.values = true := by
  decide +kernel
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1348tll c1348tlr (by decide +kernel) c1348tll_closed c1348tlr_closed
theorem c1348trl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348trl.values = true := by
  decide +kernel
theorem c1348trr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348trr.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1348trl c1348trr (by decide +kernel) c1348trl_closed c1348trr_closed
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 15382068487
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x31e728100000021e5400000022819456013e962515be8fa580000879ca04002d98f91c000a27d99200028000408000000004025158000100000a043e470002d1f6648
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16400222fc0593ecc8bf0001663ce08059004fb460164fa3ed18b2889f65b12ca347d96c4b2889f47ad2ca20001684b2880027ad2ca347d1eb4000010f382
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65849237) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa3ec27da8fa09f47d1f663c087804f7d9800200010000), (unpackWindows 4 3 5 0x16459440028000), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65849237) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 15388468487
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15b35e54b2880005a10000d79ca0400000087950000fb35e54002d9af91c00000008a040028000408000000004025158000100000a043e47000021e7281
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x164fb362fc05956cd8bf000a27d9b28002dab66ca016400222fc059004fb460164fb56d18000010f3822ca227daad4b28dab6ab5000166bce0805956d5b46
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 766785890221) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb56c27dab6abed5b35e043c027d6cd7d9a00200010000), (unpackWindows 4 3 5 0x16459440028000), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 766785890221) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 15401268487
noncomputable def c1351tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c7fcc00c70313333ccc0000c00f000fcc
noncomputable def c1351tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfd00f703dcfc4ff1ffc4c3d
noncomputable def c1351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1351tll c1351tlr
noncomputable def c1351trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c3c8cf23ff7ffd03cbcf2
noncomputable def c1351trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfffffec0ff0ff0ffb3fec3f8cfef3f8ffe
noncomputable def c1351tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1351trl c1351trr
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1351t⟩
theorem c1351tll_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tll.values = true := by
  decide +kernel
theorem c1351tlr_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tlr.values = true := by
  decide +kernel
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1351tll c1351tlr (by decide +kernel) c1351tll_closed c1351tlr_closed
theorem c1351trl_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351trl.values = true := by
  decide +kernel
theorem c1351trr_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351trr.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1351trl c1351trr (by decide +kernel) c1351trl_closed c1351trr_closed
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 15404468487
noncomputable def c1352tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc310fc7fcc00c70313333ccc0000c00f000fcc
noncomputable def c1352tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdc0f4c3d3fc7ff100f7c3d
noncomputable def c1352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1352tll c1352tlr
noncomputable def c1352trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fb3f23fcbff233cbcf2f0c80f2c3c83f2
noncomputable def c1352trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfffffec0ff0ff0ffb3fec3f8cfef3f8ffe
noncomputable def c1352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1352trl c1352trr
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1352t⟩
theorem c1352tll_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tll.values = true := by
  decide +kernel
theorem c1352tlr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tlr.values = true := by
  decide +kernel
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1352tll c1352tlr (by decide +kernel) c1352tll_closed c1352tlr_closed
theorem c1352trl_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352trl.values = true := by
  decide +kernel
theorem c1352trr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352trr.values = true := by
  decide +kernel
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1352trl c1352trr (by decide +kernel) c1352trl_closed c1352trr_closed
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 15407668487
noncomputable def c1353tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c43f100c703130c7ccc3f33c000000c003333fcc
noncomputable def c1353tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdf3f43fdcff4c3df0f403d3fc7ff1c0f4cfd
noncomputable def c1353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1353tll c1353tlr
noncomputable def c1353trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f83fe03fb0fe33fb3f23fcbcf2c3c8cf20fcbff2
noncomputable def c1353trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3ff3ff30ffc3f3ffbffec0ff0ff
noncomputable def c1353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1353trl c1353trr
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1353t⟩
theorem c1353tll_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tll.values = true := by
  decide +kernel
theorem c1353tlr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tlr.values = true := by
  decide +kernel
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1353tll c1353tlr (by decide +kernel) c1353tll_closed c1353tlr_closed
theorem c1353trl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353trl.values = true := by
  decide +kernel
theorem c1353trr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353trr.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1353trl c1353trr (by decide +kernel) c1353trl_closed c1353trr_closed
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 15414068487
noncomputable def c1354tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc0ccf00f3c003f0003c00000030003c00033c0
noncomputable def c1354tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcc0cf30f3cc0ff303ccc3ff0030cc3c330fccc
noncomputable def c1354tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212928) c1354tlll c1354tllr
noncomputable def c1354tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303dcffc4003d0c0f733f1cc0c40f3100fc40ff1
noncomputable def c1354tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fdcf3f403fd30ff73f3d33cf7cf3d0fcf730fd
noncomputable def c1354tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c1354tlrl c1354tlrr
noncomputable def c1354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1354tll c1354tlr
noncomputable def c1354trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf2cfff400f2033cbcffdccff40ffd33ff43ffd
noncomputable def c1354trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfe003f8c0fef03fb3ff23f3c80ff20ffc8fff2
noncomputable def c1354trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1354trll c1354trlr
noncomputable def c1354trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3ff3ff8c03ff00fc0ffef33f8c3fef0ff8cffe
noncomputable def c1354trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffc3ff33fffccff303ffc0ff333fcc3ff
noncomputable def c1354trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249663) c1354trrl c1354trrr
noncomputable def c1354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c1354trl c1354trr
noncomputable def c1354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1354tl c1354tr
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0x3f30fc300), c1354t⟩
theorem c1354tlll_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tlll.values = true := by
  decide +kernel
theorem c1354tllr_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tllr.values = true := by
  decide +kernel
theorem c1354tll_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212928) c1354tlll c1354tllr (by decide +kernel) c1354tlll_closed c1354tllr_closed
theorem c1354tlrl_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tlrl.values = true := by
  decide +kernel
theorem c1354tlrr_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tlrr.values = true := by
  decide +kernel
theorem c1354tlr_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c1354tlrl c1354tlrr (by decide +kernel) c1354tlrl_closed c1354tlrr_closed
theorem c1354tl_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1354tll c1354tlr (by decide +kernel) c1354tll_closed c1354tlr_closed
theorem c1354trll_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354trll.values = true := by
  decide +kernel
theorem c1354trlr_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354trlr.values = true := by
  decide +kernel
theorem c1354trl_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1354trll c1354trlr (by decide +kernel) c1354trll_closed c1354trlr_closed
theorem c1354trrl_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354trrl.values = true := by
  decide +kernel
theorem c1354trrr_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354trrr.values = true := by
  decide +kernel
theorem c1354trr_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249663) c1354trrl c1354trrr (by decide +kernel) c1354trrl_closed c1354trrr_closed
theorem c1354tr_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c1354trl c1354trr (by decide +kernel) c1354trl_closed c1354trr_closed
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1354tl c1354tr (by decide +kernel) c1354tl_closed c1354tr_closed
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 15417268487
noncomputable def c1355tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c7fcc00c70313333ccc0000c00f000fcc
noncomputable def c1355tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff7c3d33f43fd00f703dcfc4ff1ffc4c3d
noncomputable def c1355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1355tll c1355tlr
noncomputable def c1355trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb3f23fcbff233cbcf2fff40f2c3c83f2
noncomputable def c1355trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fffffb03fc3ff3fe33fbcfe0ff8ffe
noncomputable def c1355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1355trl c1355trr
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1355t⟩
theorem c1355tll_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tll.values = true := by
  decide +kernel
theorem c1355tlr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tlr.values = true := by
  decide +kernel
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1355tll c1355tlr (by decide +kernel) c1355tll_closed c1355tlr_closed
theorem c1355trl_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355trl.values = true := by
  decide +kernel
theorem c1355trr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355trr.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1355trl c1355trr (by decide +kernel) c1355trl_closed c1355trr_closed
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 15420468487
noncomputable def c1356tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c7fcc00c70313333ccc0000c00f000fcc
noncomputable def c1356tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff7c3d33f43fd00f703dcfc4ff1ffc4c3d
noncomputable def c1356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1356tll c1356tlr
noncomputable def c1356trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb3f23fcbff233cbcf2fff40f2c3c83f2
noncomputable def c1356trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fffffb03fc3ff3fe33fbcfe0ff8ffe
noncomputable def c1356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1356trl c1356trr
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1356t⟩
theorem c1356tll_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tll.values = true := by
  decide +kernel
theorem c1356tlr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tlr.values = true := by
  decide +kernel
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1356tll c1356tlr (by decide +kernel) c1356tll_closed c1356tlr_closed
theorem c1356trl_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356trl.values = true := by
  decide +kernel
theorem c1356trr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356trr.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1356trl c1356trr (by decide +kernel) c1356trl_closed c1356trr_closed
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 16649268487
noncomputable def c1357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1ff30031c0c7ccc0000c003330fcc
noncomputable def c1357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3f43fdcff703d3fc7ff100f40fd
noncomputable def c1357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1357tll c1357tlr
noncomputable def c1357trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc8cf230c80f2c3cbcf2
noncomputable def c1357trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcfce33383cecf3bfce
noncomputable def c1357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1357trl c1357trr
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1357t⟩
theorem c1357tll_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tll.values = true := by
  decide +kernel
theorem c1357tlr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tlr.values = true := by
  decide +kernel
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1357tll c1357tlr (by decide +kernel) c1357tll_closed c1357tlr_closed
theorem c1357trl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357trl.values = true := by
  decide +kernel
theorem c1357trr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357trr.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1357trl c1357trr (by decide +kernel) c1357trl_closed c1357trr_closed
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 16665268487
noncomputable def c1358tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c4331ff33ccc3f30031ff03cc03f00f000000c003300ccc
noncomputable def c1358tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3d03f733dc0f433d3cf4ff1ffc43f13cc7f31cfc403d
noncomputable def c1358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1358tll c1358tlr
noncomputable def c1358trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff20fc8cf2f3cb3f203c8c323cc8ffd0ff73fdfff70f2
noncomputable def c1358trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03f3f3bfceccffcce0f3b0ce3c380ce333b3ce
noncomputable def c1358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1358trl c1358trr
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1358t⟩
theorem c1358tll_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tll.values = true := by
  decide +kernel
theorem c1358tlr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tlr.values = true := by
  decide +kernel
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1358tll c1358tlr (by decide +kernel) c1358tll_closed c1358tlr_closed
theorem c1358trl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358trl.values = true := by
  decide +kernel
theorem c1358trr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358trr.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1358trl c1358trr (by decide +kernel) c1358trl_closed c1358trr_closed
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 16668468487
noncomputable def c1359tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd303f40ff1000c403f1000f43ccc0cf303c000000030000c3303fcc
noncomputable def c1359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3cb3cf2ccccb3f32003cb30320f0c8cffd30ff40ffd0c0cb3c32
noncomputable def c1359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1359tll c1359tlr
noncomputable def c1359trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc38cf0e3303b3c0e30c3b3ff2300380ff20cfcb33f20ffcb300e
noncomputable def c1359trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff33cfcc0ff333fcc03f330ff33cecc33b3ccecff38c33f
noncomputable def c1359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c1359trl c1359trr
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1359t⟩
theorem c1359tll_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tll.values = true := by
  decide +kernel
theorem c1359tlr_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tlr.values = true := by
  decide +kernel
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1359tll c1359tlr (by decide +kernel) c1359tll_closed c1359tlr_closed
theorem c1359trl_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359trl.values = true := by
  decide +kernel
theorem c1359trr_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359trr.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c1359trl c1359trr (by decide +kernel) c1359trl_closed c1359trr_closed
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 16671668487
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf233ff7303230ff4003d303f40ffd00fc43fcc000c430cc0000030000cf300ff1
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff303fcc3ff30cff3fce300fccf3fcc33b3ff2cc0380ff20cfcb33f20ffcb33ce
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 16681268487
noncomputable def c1361tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c310fc7fcc00c70313333ccc0000c00f000fcc
noncomputable def c1361tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40fdc3f4cfdc0f4c3d3fc7ff100f7c3d
noncomputable def c1361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1361tll c1361tlr
noncomputable def c1361trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcbcf20fcb3f203cb0f23ff7ffd30c8cf2
noncomputable def c1361trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffcffefffb03ff3f83fe03fb0fe33fb3fe
noncomputable def c1361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1361trl c1361trr
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1361t⟩
theorem c1361tll_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tll.values = true := by
  decide +kernel
theorem c1361tlr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tlr.values = true := by
  decide +kernel
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1361tll c1361tlr (by decide +kernel) c1361tll_closed c1361tlr_closed
theorem c1361trl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361trl.values = true := by
  decide +kernel
theorem c1361trr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361trr.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1361trl c1361trr (by decide +kernel) c1361trl_closed c1361trr_closed
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 16684468487
noncomputable def c1362tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc4031c0c43f1f330fcc0000c003333fcc
noncomputable def c1362tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd03f70fdffc403dc0f4cfd
noncomputable def c1362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1362tll c1362tlr
noncomputable def c1362trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c3c8cf230cbc3203cbcf2
noncomputable def c1362trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfffffec0ff0ff0ffb3fef0f8cfef3f8ffe
noncomputable def c1362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1362trl c1362trr
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1362t⟩
theorem c1362tll_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tll.values = true := by
  decide +kernel
theorem c1362tlr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tlr.values = true := by
  decide +kernel
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1362tll c1362tlr (by decide +kernel) c1362tll_closed c1362tlr_closed
theorem c1362trl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362trl.values = true := by
  decide +kernel
theorem c1362trr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362trr.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1362trl c1362trr (by decide +kernel) c1362trl_closed c1362trr_closed
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 16694068487
noncomputable def c1363tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f303cccf30ccc03330ccf330fc00f033c033000003000f00f303fc0
noncomputable def c1363tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf733d3cf703dffc403d0cf73f1fcc43f1ccc4031c0c43313cc4ff1
noncomputable def c1363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1363tll c1363tlr
noncomputable def c1363trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f8ff2ffc83f233cbcf2cfc80f230c8f323ff70fd0ff73fdfff70f2
noncomputable def c1363trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff33fc0fc33f03ffffecff8ffef3f80fec3f8cfe0ff803f
noncomputable def c1363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1363trl c1363trr
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1363t⟩
theorem c1363tll_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tll.values = true := by
  decide +kernel
theorem c1363tlr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tlr.values = true := by
  decide +kernel
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1363tll c1363tlr (by decide +kernel) c1363tll_closed c1363tlr_closed
theorem c1363trl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363trl.values = true := by
  decide +kernel
theorem c1363trr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363trr.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1363trl c1363trr (by decide +kernel) c1363trl_closed c1363trr_closed
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 16697268487
noncomputable def c1364tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1ff30031c0c7ccc0000c003330fcc
noncomputable def c1364tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3f43fdcff703d3fc7ff100f40fd
noncomputable def c1364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1364tll c1364tlr
noncomputable def c1364trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc8cf230c80f2c3cbcf2
noncomputable def c1364trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcffe33f83fecffbffe
noncomputable def c1364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1364trl c1364trr
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1364t⟩
theorem c1364tll_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tll.values = true := by
  decide +kernel
theorem c1364tlr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tlr.values = true := by
  decide +kernel
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1364tll c1364tlr (by decide +kernel) c1364tll_closed c1364tlr_closed
theorem c1364trl_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364trl.values = true := by
  decide +kernel
theorem c1364trr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364trr.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1364trl c1364trr (by decide +kernel) c1364trl_closed c1364trr_closed
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 16700468487
noncomputable def c1365tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc4031c0c43f1f330fcc0000c003333fcc
noncomputable def c1365tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40fdffc403dc0f70fd
noncomputable def c1365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1365tll c1365tlr
noncomputable def c1365trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ecfc8ff2ffcbcf203cb0f233c83f2
noncomputable def c1365trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fffffb03fc3ff3fec3f8cfe0ff8ffe
noncomputable def c1365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1365trl c1365trr
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1365t⟩
theorem c1365tll_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tll.values = true := by
  decide +kernel
theorem c1365tlr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tlr.values = true := by
  decide +kernel
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1365tll c1365tlr (by decide +kernel) c1365tll_closed c1365tlr_closed
theorem c1365trl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365trl.values = true := by
  decide +kernel
theorem c1365trr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365trr.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1365trl c1365trr (by decide +kernel) c1365trl_closed c1365trr_closed
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 16703668487
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd03ff403f103fc4003d0cf303fcc0000030000c3300031
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33fff3ffe300fcc0ffcc0fb30fe003c833f203fcb33fe
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 18114868487
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f1000c4c0f1f03c4f00c000003000cc03030cc
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f3000fc003cc00cc03200fc4003dc00c800f2
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 18946868487
noncomputable def c1368tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fc703f130fc70031fc330003100fc730ccf033030ccc033000000c00000cc30330f0cc
noncomputable def c1368tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c03fc00fcc03fcc0cfc0f20c0cc003fc03cb003d003cbf3f1ccfc4f3f1000f4c0f2
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1368t⟩
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tl.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tr.values = true := by
  decide +kernel
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 20482868487
noncomputable def c1369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ff33f00f433d03c8ccc00c4f000000c0033003f1
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1369t⟩
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  decide +kernel
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part048
