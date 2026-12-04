import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c1312M : Machine 4 := unpackMachine4 21071360677
noncomputable def c1312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc32303b00303f00c100c00f000f03c1
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1312t⟩
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  decide +kernel
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 22351360677
noncomputable def c1313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c0c100c003c03f0c32
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1313t⟩
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  decide +kernel
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 23631360677
noncomputable def c1314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c83c130c80f203f03fc00c03f000f00c1
noncomputable def c1314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff00ff03fc3ff0033038cce3f38c03
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1314t⟩
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tl.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tr.values = true := by
  decide +kernel
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 719416677
noncomputable def c1315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070fc0c07301c3c003c00c0c3003c00fc
noncomputable def c1315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c334c323038fc1c3043c1cf040cd
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1315t⟩
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tl.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tr.values = true := by
  decide +kernel
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 719424677
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x304c0cd0f3f0ccfcf33f33cfccc3f000fc0c3f0003c000c33030cc0f00cfc
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cfc0f3300cf330e3cc3bc0333c038f3320c03833320c0c8f032cccc8330e
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 719496677
noncomputable def c1317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303330c8c0e03f73c13f070fdc3070fc030403c00c0c3003f03c1
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1317t⟩
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  decide +kernel
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 719512677
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c133f3cfc03040fc00c0c3000f30fc
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfc0ec3f4c32303b033
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 1039368677
noncomputable def c1319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330f34c3230380fc00c0cf000f00c1
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1319t⟩
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  decide +kernel
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 1039376677
noncomputable def c1320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b03303343cd30c8001030403c00c0cf003f000d
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1320t⟩
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  decide +kernel
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 1039424677
noncomputable def c1321tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c1003f00cfc003043ff0000c030f0033c0003c
noncomputable def c1321tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fccc03330fcc300e03f34303203cc83f0e
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1321t⟩
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tl.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tr.values = true := by
  decide +kernel
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 1039432677
noncomputable def c1322tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c1003f00cfc003043ff0000c030f0033c0003c
noncomputable def c1322tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fcc0f3330fcc3f0e03f3430320c038c033
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1322t⟩
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tl.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tr.values = true := by
  decide +kernel
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 1039448677
noncomputable def c1323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033303bc0efff43fd3ff4c32f3f00fc33f3cf000c0cf000f00c1
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1323t⟩
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  decide +kernel
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 1039456677
noncomputable def c1324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3040fcc3f3c01f3c003c00c303033c303c
noncomputable def c1324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0ccffdfff4c32f3f43fdf307c3d33f73fd
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1324t⟩
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tl.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tr.values = true := by
  decide +kernel
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 2447360677
noncomputable def c1325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf00f3038c3233c8cce03043fccff00fc00c003cc3f30c1
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1325t⟩
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  decide +kernel
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 3727360677
noncomputable def c1326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f333b03333cb0c130c8c0e00043fccff00fc00c003cc3f00c1
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1326t⟩
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  decide +kernel
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 5007360677
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3043fccff00c100f00fc00c00f0c3c30fc
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3038ccec0ccc32cf04fc100c8cf2
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 10127360677
noncomputable def c1328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01c3f03fccff303c00c303000f00fc
noncomputable def c1328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cccec0cccf2c304cc130c8c0e
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1328t⟩
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tl.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tr.values = true := by
  decide +kernel
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 11407360677
noncomputable def c1329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03ccf23038cce0ff00c100c003c03f0c32
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1329t⟩
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  decide +kernel
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 12687360677
noncomputable def c1330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0e3fc8c0e03c8c323cc8cf203040fc0ff003c00c03f00cf03c1
noncomputable def c1330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cfc03f3f3003c30f3cccc33cccc0333338fcec0cf0f3
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1330t⟩
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tl.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tr.values = true := by
  decide +kernel
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 16527360677
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01c3f03fccff303c00c303000f00fc
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccec0cccf2c304cc130c8c0e
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 17807360677
noncomputable def c1332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf03f3038c3233c8cce03043fccff00fc00c003cc3f30c1
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1332t⟩
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  decide +kernel
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 19087360677
noncomputable def c1333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff00c1c3070fc00c003c03f03fc
noncomputable def c1333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3300fccce30380cec33b033
noncomputable def c1333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1333tl c1333tr
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1333t⟩
theorem c1333tl_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tl.values = true := by
  decide +kernel
theorem c1333tr_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tr.values = true := by
  decide +kernel
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1333tl c1333tr (by decide +kernel) c1333tl_closed c1333tr_closed
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 22927360677
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccec0cccf23304c3230380c10ff33fc03f003000f303cc3f30c1
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 24207360677
noncomputable def c1335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0fccf23038cce0ff00c100c003c03f0c32
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1335t⟩
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  decide +kernel
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 25487360677
noncomputable def c1336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f230383c130c8cf203f03fc00c03f000f00c1
noncomputable def c1336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff33cc3f30f38fcec0ccff3
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1336t⟩
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tl.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tr.values = true := by
  decide +kernel
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 5071360677
noncomputable def c1337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3cfc0ccc0e0338cf300c80c10f0403c00c00f003f0c32
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1337t⟩
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  decide +kernel
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 10191360677
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c04301cc073fcc3f03fc300703ccfc003cc3c0030c0c00f00fc00fc
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cf33ccfcec0cf00f3038fc130c83c1c304cc1cf04cce
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 11471360677
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc8c0e3cc8c320cc8cf203040fc0ff003c00c00f00cf03c1
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3f30f3fcf00fc33f0f333cf0333338fcecccf3f3
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 15311360677
noncomputable def c1340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33cfc0ec0cfcf330cbcfc03040fc00c003c33f0c0e
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1340t⟩
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  decide +kernel
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 22991360677
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f073fc03070c103f30fc00c003cc0f03fc
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffccf3c0ff0ff3338fce3f04c32303b033
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 24271360677
noncomputable def c1342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83c130c8cf203f03fc00c03f000f00c1
noncomputable def c1342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff0ff0fff0333038cce3f38cf3
noncomputable def c1342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1342tl c1342tr
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1342t⟩
theorem c1342tl_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tl.values = true := by
  decide +kernel
theorem c1342tr_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tr.values = true := by
  decide +kernel
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1342tl c1342tr (by decide +kernel) c1342tl_closed c1342tr_closed
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 793032677
noncomputable def c1343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304c01f0040c1c0f00fc00c303000f30fc
noncomputable def c1343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330ccc32f30400dc034c0e
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1343t⟩
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tl.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tr.values = true := by
  decide +kernel
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 1317832677
noncomputable def c1344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0c3c3c13334c3200f00fc00c3c3003c00c1
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1344t⟩
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  decide +kernel
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 2597832677
noncomputable def c1345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3334c3230f80fc00c3c3000f00c1
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1345t⟩
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  decide +kernel
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 3877832677
noncomputable def c1346tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26998071bb0001d1bc6ec00020071bb07266001d69269980075a4726601c6ec1c99800048c9a6600012326b98000180000000006008b980001800008000123000200075a4
noncomputable def c1346tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x116000e9353358003a4d0000000c8040000e37711000178ddce400746f14dc72671bc5371c9980714dc9a671bc6ec000700714dc9a6601c5372699c6f14dc
noncomputable def c1346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1965424581552) c1346tll c1346tlr
noncomputable def c1346trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4cd238de7180e4de379c60392000e71933480039c6039238de719334800038201160002679334de37a4d4cd238de9340e4de37a4d01120000e09335800099e
noncomputable def c1346trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x726601d18be699807462f72671bd189e699c6f4627000801d18bc0e65e378d24cd978de3480e60e378d20118000e34933600038d24cd838de34800746f4627
noncomputable def c1346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319861713350) c1346trl c1346trr
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61352409677) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f1b8e378de201c40018000), (unpackWindows 9 3 5 0x4d3372660039335808b4cd207240020000), c1346t⟩
theorem c1346tll_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tll.values = true := by
  decide +kernel
theorem c1346tlr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tlr.values = true := by
  decide +kernel
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1965424581552) c1346tll c1346tlr (by decide +kernel) c1346tll_closed c1346tlr_closed
theorem c1346trl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346trl.values = true := by
  decide +kernel
theorem c1346trr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346trr.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319861713350) c1346trl c1346trr (by decide +kernel) c1346trl_closed c1346trr_closed
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61352409677) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 7717832677
noncomputable def c1347tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f033cf3c3ff000c3c30fcc003c
noncomputable def c1347tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0304ccdf334ffc33f3cfc0ff3ffc
noncomputable def c1347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1347tll c1347tlr
noncomputable def c1347trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3c8ff2ffcbf3230cbc323cc8cf2
noncomputable def c1347trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffff830f3c3fcfe3cfbf3e33f8ffe
noncomputable def c1347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1347trl c1347trr
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1347t⟩
theorem c1347tll_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tll.values = true := by
  decide +kernel
theorem c1347tlr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tlr.values = true := by
  decide +kernel
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1347tll c1347tlr (by decide +kernel) c1347tll_closed c1347tlr_closed
theorem c1347trl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347trl.values = true := by
  decide +kernel
theorem c1347trr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347trr.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1347trl c1347trr (by decide +kernel) c1347trl_closed c1347trr_closed
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 8997832677
noncomputable def c1348tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x72e601c56926b980715a472e6001d6926b980075a4001c01c5691cb9800048c9ae600012326b98000180000000006008b980001800008000123000200075a4
noncomputable def c1348tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cb9d194bb09ae74652ec1cb98074bb09ae601d2ec00075194bb072e74bc56926b9d2f15a472e746456926b9d1915a4001d4bc56900070074bb0
noncomputable def c1348tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1964578212) c1348tlll c1348tllr
noncomputable def c1348tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9ae74bd137000000032019ae7465137000752f44dc72e74bd13726b980744dc001d465137000700744dc72e74bd2ec26b9d2f4bb072e601d1371cb9d1944dc
noncomputable def c1348tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe5b28ca4d5cd6ca329357358003a4d03963a329357358e8ca4d0000ca5dce40005e977390000ca31ce40005e8c73900003a5dce40458003a4d
noncomputable def c1348tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15255313) c1348tlrl c1348tlrr
noncomputable def c1348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1966033840) c1348tll c1348tlr
noncomputable def c1348trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5cd600026780e580039c601120000e09734800038201160002679735b297a4d03977a5e9357358e97a4d5cd77a329340e58e97a4d0396ca5e935735de97a4d
noncomputable def c1348trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1735b2979c603977a5e7180e58e979c65cd63a5e7180e5b2979c65cd6ca327180e5de8c9c603963a327197358e8c9c60396ca32719735de8c9c6
noncomputable def c1348trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594909276614) c1348trll c1348trlr
noncomputable def c1348trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17348e978d20392ca5e3480e4de8c8d25cd37a323480e48e978d25cd23a323480e4b28c8d20392000e34973480038d203923a32349734b28c8d2
noncomputable def c1348trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cb9d2f462f9ae74bd18bdcb9d19462f9ae746518bc00752f462f72e601d18be6b9807462f03937a5e349734de978d2000801d18bc007519462f
noncomputable def c1348trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594693875922) c1348trrl c1348trrr
noncomputable def c1348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1595008448966) c1348trl c1348trr
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61705079373) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17a5d94b8e97a5e9465003a5e8c65183a300018000), (unpackWindows 8 3 5 0x9ae6e5cc0072e6b0396022c0020000), c1348t⟩
theorem c1348tlll_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tlll.values = true := by
  decide +kernel
theorem c1348tllr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tllr.values = true := by
  decide +kernel
theorem c1348tll_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1964578212) c1348tlll c1348tllr (by decide +kernel) c1348tlll_closed c1348tllr_closed
theorem c1348tlrl_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tlrl.values = true := by
  decide +kernel
theorem c1348tlrr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tlrr.values = true := by
  decide +kernel
theorem c1348tlr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15255313) c1348tlrl c1348tlrr (by decide +kernel) c1348tlrl_closed c1348tlrr_closed
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1966033840) c1348tll c1348tlr (by decide +kernel) c1348tll_closed c1348tlr_closed
theorem c1348trll_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348trll.values = true := by
  decide +kernel
theorem c1348trlr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348trlr.values = true := by
  decide +kernel
theorem c1348trl_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594909276614) c1348trll c1348trlr (by decide +kernel) c1348trll_closed c1348trlr_closed
theorem c1348trrl_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348trrl.values = true := by
  decide +kernel
theorem c1348trrr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348trrr.values = true := by
  decide +kernel
theorem c1348trr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594693875922) c1348trrl c1348trrr (by decide +kernel) c1348trrl_closed c1348trrr_closed
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1595008448966) c1348trl c1348trr (by decide +kernel) c1348trl_closed c1348trr_closed
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61705079373) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 10277832677
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc1003f00cfc000f0f3f03ffc00c3c3c3c0ff30003c0fc30000c0f0303ccc0fcf0
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f0fcf8030f0f0f83f320c0f8333e0f0c83032030c833cd0c3343ccd0ff343332
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 15397832677
noncomputable def c1350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f30c8cc13334c3e03040fcc3f003c00c3c30c0f30c1
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1350t⟩
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  decide +kernel
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 16677832677
noncomputable def c1351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x304ccd0ff0ffcfff00fc33f003c00c3c30f0f3cfc
noncomputable def c1351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfccfef3f833ff3c8c3e30cbc3233cbc3e
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1351t⟩
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tl.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tr.values = true := by
  decide +kernel
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 20517832677
noncomputable def c1352tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf003cf0f033c03c3cf000c3c30fcc3ff0
noncomputable def c1352tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03043c13334ffc33f3cfc0ff3ffc
noncomputable def c1352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1352tll c1352tlr
noncomputable def c1352trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcf23fcbff23ccbf32ff34c32f0c8cf2
noncomputable def c1352trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cffcfe3cfbf3e33f8ffe
noncomputable def c1352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1352trl c1352trr
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1352t⟩
theorem c1352tll_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tll.values = true := by
  decide +kernel
theorem c1352tlr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tlr.values = true := by
  decide +kernel
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1352tll c1352tlr (by decide +kernel) c1352tll_closed c1352tlr_closed
theorem c1352trl_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352trl.values = true := by
  decide +kernel
theorem c1352trr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352trr.values = true := by
  decide +kernel
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1352trl c1352trr (by decide +kernel) c1352trl_closed c1352trr_closed
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 21797832677
noncomputable def c1353tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26b98074bb4001d46d2ed00070074bb472e6001d6926b980075a472e601d2ed1cb9800048c9ae600012326b98000180000000006008b980001800008000123000200075a4
noncomputable def c1353tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x116000e9357358003a4d0000000c8040000e8d7110000da35ce400751b15dc72e746c5771cb980715dc9ae746d2ed000700715dc9ae601c57726b9d1b15dc
noncomputable def c1353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974025800628) c1353tll c1353tlr
noncomputable def c1353trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5cd63a367180e5b68d9c60396000e71973580039c603963a36719734800038201160002679735b68da4d5cd63a369340e5b68da4d01120000e09735800099e
noncomputable def c1353trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x72e746d1abe6b9d1b46af72e601d1abe6b980746af001d46d1abc0ebb68d8d25ceeda363480eb8e8d8d203ae000e34973b80038d25cee3a3634800200746af
noncomputable def c1353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594966464966) c1353trl c1353trr
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61621197389) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x28da00746d1a3a340018000), (unpackWindows 8 3 5 0x9ae6e5cc0072e6b0396022c0020000), c1353t⟩
theorem c1353tll_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353tll.values = true := by
  decide +kernel
theorem c1353tlr_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353tlr.values = true := by
  decide +kernel
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974025800628) c1353tll c1353tlr (by decide +kernel) c1353tll_closed c1353tlr_closed
theorem c1353trl_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353trl.values = true := by
  decide +kernel
theorem c1353trr_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353trr.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594966464966) c1353trl c1353trr (by decide +kernel) c1353trl_closed c1353trr_closed
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61621197389) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 23077832677
noncomputable def c1354tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf003c30f3c3cf3c03f000c3c30fcc3ff0
noncomputable def c1354tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340c10f04ccd0ff0ffc03f0cfcf3f3ffc
noncomputable def c1354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1354tll c1354tlr
noncomputable def c1354trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff230f8cf2f3c8ff23ccbf32ff34c32f0c80f2
noncomputable def c1354trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffffe0cfcf3f33fbcfe3cfbf3e03f8ffe
noncomputable def c1354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1354trl c1354trr
noncomputable def c1354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1354tl c1354tr
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1354t⟩
theorem c1354tll_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tll.values = true := by
  decide +kernel
theorem c1354tlr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tlr.values = true := by
  decide +kernel
theorem c1354tl_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1354tll c1354tlr (by decide +kernel) c1354tll_closed c1354tlr_closed
theorem c1354trl_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354trl.values = true := by
  decide +kernel
theorem c1354trr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354trr.values = true := by
  decide +kernel
theorem c1354tr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1354trl c1354trr (by decide +kernel) c1354trl_closed c1354trr_closed
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1354tl c1354tr (by decide +kernel) c1354tl_closed c1354tr_closed
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 1317912677
noncomputable def c1355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f4c3230f80fc00c3c3000f00c1
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1355t⟩
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  decide +kernel
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 3877912677
noncomputable def c1356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c133f4cfcf3f00c130f00fc00c3c3000f30fc
noncomputable def c1356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff0f80fe30cbc3230fb0fe
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1356t⟩
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tl.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tr.values = true := by
  decide +kernel
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 7717912677
noncomputable def c1357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf003cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c1357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfff00c133f43fc03f0cfcf3f0ffc
noncomputable def c1357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1357tll c1357tlr
noncomputable def c1357trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcf23fcbff23ccbf32fff4c32f0c8cf2
noncomputable def c1357trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffff83cf3f3fcfe3cfbf3e33f8ffe
noncomputable def c1357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1357trl c1357trr
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1357t⟩
theorem c1357tll_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tll.values = true := by
  decide +kernel
theorem c1357tlr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tlr.values = true := by
  decide +kernel
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1357tll c1357tlr (by decide +kernel) c1357tll_closed c1357tlr_closed
theorem c1357trl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357trl.values = true := by
  decide +kernel
theorem c1357trr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357trr.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1357trl c1357trr (by decide +kernel) c1357trl_closed c1357trr_closed
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 8997912677
noncomputable def c1358tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x229880075a48a62000123000200075a47262001d690002000048c000000006008b980001808ae60000601c98800048c
noncomputable def c1358tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a635bd6ec000756f5bb072635bd6ec1c98d595bb0726201d6ec22988075bb0001d5656ec2298d595bb0
noncomputable def c1358tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879530416) c1358tlll c1358tllr
noncomputable def c1358tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3201001d5bd5371c98d6f54dc8a635bd5371c98d5954dc726201d537229880754dc001d5655372298d5954dc
noncomputable def c1358tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x392cab2b140e48eacac54c523ab2b1400032b77390000cab1ce40005eac73900003addce40005eb7739
noncomputable def c1358tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15386385) c1358tlrl c1358tlrr
noncomputable def c1358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879528668) c1358tll c1358tlr
noncomputable def c1358trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x458003acd4c52cadeb140e4deb7ac54c537adeb153148eb7ac503937ab2b15314deacac503923adeb140e4b2b7ac5
noncomputable def c1358trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c523ab235931480038d603923ab2359315800099e01120000e093148000382011600026780e480038d6
noncomputable def c1358trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311441435341) c1358trll c1358trlr
noncomputable def c1358trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1314deb78d60392cade359314b2b78d603937ade3580e48eb78d64c52cab23580e4deac8d64c537ab23593148eb78d6
noncomputable def c1358trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a6201d58bc002007562f726201d58bdc98d6f56277263565589e298d595627001d5bd589e298d6f5627
noncomputable def c1358trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1968789031) c1358trrl c1358trrr
noncomputable def c1358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61390637270) c1358trl c1358trr
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311226120901) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17add95b8eb7adeb565403adeac65583ab00018000), (unpackWindows 9 3 5 0x453172620039315808b4c5207240020000), c1358t⟩
theorem c1358tlll_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tlll.values = true := by
  decide +kernel
theorem c1358tllr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tllr.values = true := by
  decide +kernel
theorem c1358tll_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879530416) c1358tlll c1358tllr (by decide +kernel) c1358tlll_closed c1358tllr_closed
theorem c1358tlrl_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tlrl.values = true := by
  decide +kernel
theorem c1358tlrr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tlrr.values = true := by
  decide +kernel
theorem c1358tlr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15386385) c1358tlrl c1358tlrr (by decide +kernel) c1358tlrl_closed c1358tlrr_closed
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879528668) c1358tll c1358tlr (by decide +kernel) c1358tll_closed c1358tlr_closed
theorem c1358trll_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358trll.values = true := by
  decide +kernel
theorem c1358trlr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358trlr.values = true := by
  decide +kernel
theorem c1358trl_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311441435341) c1358trll c1358trlr (by decide +kernel) c1358trll_closed c1358trlr_closed
theorem c1358trrl_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358trrl.values = true := by
  decide +kernel
theorem c1358trrr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358trrr.values = true := by
  decide +kernel
theorem c1358trr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1968789031) c1358trrl c1358trrr (by decide +kernel) c1358trrl_closed c1358trrr_closed
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61390637270) c1358trl c1358trr (by decide +kernel) c1358trl_closed c1358trr_closed
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311226120901) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 10277912677
noncomputable def c1359tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1000f000fc033f0f3f0000c0f030033c0fff0
noncomputable def c1359tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c3f3e00f3c0f320c3f43ffd0c0c8303e
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1359t⟩
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tl.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tr.values = true := by
  decide +kernel
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 14117912677
noncomputable def c1360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30fbcfd30cbc3e0304cfcf3f003c00c3c3003f0cfd
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1360t⟩
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  decide +kernel
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 15397912677
noncomputable def c1361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f4c3230f80fc00c3c3000f00c1
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1361t⟩
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  decide +kernel
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 16677912677
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33f3cfc0307c3c00c3c3000f00fc
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3f83ff3fffc3e30cbc3230f8cfe
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 20517912677
noncomputable def c1363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffcf3f03fcfff3c3c03f03f000c3c3000f0cfc
noncomputable def c1363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3ffbffe0fffc3e33fbc32f3f4c3230fbcfe
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1363t⟩
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  decide +kernel
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 21797912677
noncomputable def c1364tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1c01d6ed000200075a475e2001d69237880075a400080001231d78800048c000000006008b980001808ae60000602378800048c
noncomputable def c1364tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f1b8eadac500003ab5c4400036ad73903ae3ab6b16378d5b5bb48de201d6ed000755b5bb475e356d6ed00000003201
noncomputable def c1364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2025211780020) c1364tll c1364tlr
noncomputable def c1364trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f1b80038d60116000267af15800099e03ae000e3580448000382bc6edab6b140458003acdbc56000eb36f148000382
noncomputable def c1364trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2378d5b56df8de201d5abc00755b56df75e356d5b7c00200756afbc6e3ab63580ebb6ad8d6bc6edab6359d7880756af
noncomputable def c1364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63231940822) c1364trl c1364trr
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63273884357) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2ada80756d5a3ab40018000), (unpackWindows 9 3 5 0x5e3703af1bc5d78800ebc56022c0020000), c1364t⟩
theorem c1364tll_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tll.values = true := by
  decide +kernel
theorem c1364tlr_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tlr.values = true := by
  decide +kernel
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2025211780020) c1364tll c1364tlr (by decide +kernel) c1364tll_closed c1364tlr_closed
theorem c1364trl_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364trl.values = true := by
  decide +kernel
theorem c1364trr_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364trr.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63231940822) c1364trl c1364trr (by decide +kernel) c1364trl_closed c1364trr_closed
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63273884357) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 23077912677
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf04cfdfff03fc3ff00c133f3c3c03f03f000c3c3000f3cfc
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffffe0ff8ffe0fffc3e33f83f230cbc3230fbcfe
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 239368677
noncomputable def c1366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3230fbfcdcf34fcdc0cb0c1c3f00c100f003033c3cf003f03cd
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1366t⟩
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  decide +kernel
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 239376677
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3400103070c100f00fc00c0cf0f3c30fc
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c0c8c3230f8fcdc3343cdcf37fcd
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 239448677
noncomputable def c1368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3ef0fb0323ff7ffd30c80c133f3cfc00f003033c3cf003f03fd
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1368t⟩
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  decide +kernel
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 239456677
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1c3f3c01030403cc0f0cf000c3030f3c00fc
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef00fffdc0c8c320ff73fdf0f4cfdf3f4ffd
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 495408677
noncomputable def c1370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f80c100c003c03f0c0d
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1370t⟩
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  decide +kernel
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 495424677
noncomputable def c1371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300fc0300f803230c8c3e00340c10f0403c00c00f003f0c0d
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1371t⟩
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  decide +kernel
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 495488677
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f80c100c003c03f0c3d
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 495496677
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0fd30c8c3e03043c100c003c03f0c3d
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 8303360677
noncomputable def c1374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3ef00c0c100c003c03f0c32
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1374t⟩
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  decide +kernel
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 10863360677
noncomputable def c1375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f300c03e30fbc0300c80c10f0403c00c00f003f0c32
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1375t⟩
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  decide +kernel
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 21103360677
noncomputable def c1376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c0c100c003c03f0c32
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1376t⟩
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  decide +kernel
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 23663360677
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30f80fef00c0c100c003c03f0c32
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 751416677
noncomputable def c1378tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x83b956ac6e6e001dab00080f956ac6e6e3e55ab1b9b800058c00000000601b9480001800008000163000200076ac
noncomputable def c1378tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x80f9a5cc6e6eee6a6e00084f9a9b86e6f3e6a6e1b9b8f9a9b800213e55ab1b9bcf956ac00203e6a6e00083b9a9b8
noncomputable def c1378tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1897230063276) c1378tlll c1378tllr
noncomputable def c1378tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2edc8003e250001cd3a0448dc8003e258372000f895b9bcf9a5cc0020ee69731b9bbb9a5cc00213e697300000003201
noncomputable def c1378tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x734e84100093e69cd40084f9a7356e6f3e69cd40083b9a73500203e69cd5b9b8f9a7350008ee69cd5b9bbb9a735
noncomputable def c1378tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 553232181) c1378tlrl c1378tlrr
noncomputable def c1378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1897183946188) c1378tll c1378tlr
noncomputable def c1378trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3376807cd65bb73cd4f974046807cd65041a01f35948dcf353e5d2373cd3b9760dcf34ee5dbb73cd3b9760dcf353e5d
noncomputable def c1378trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x33768000c9e01160000e0b3758000382011a0003278106ea7cd65041ba773597376e9dcd65011ba9f3597376ea7cd65
noncomputable def c1378trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19035704677) c1378trll c1378trlr
noncomputable def c1378trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3375e9dcaea041601f2bab375807caea0417a772ba8106ea7ccd6cdda01f3358106e9dccd6cddba77335b376ea7ccd6
noncomputable def c1378trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2edcf353bf38373cd3afceedcf34ebf38373cd4efce0dc8003bf3cdd7a9f2ba88dc8000483bb72000120eedc8003bf3
noncomputable def c1378trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70307531498) c1378trrl c1378trrr
noncomputable def c1378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70464818390) c1378trl c1378trr
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 120928321) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x353e69dc00f93e69dcd0f9ae6a7cd380018000), (unpackWindows 10 3 5 0x2edcc1b92372dcdc00866ed041a02340020000), c1378t⟩
theorem c1378tlll_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tlll.values = true := by
  decide +kernel
theorem c1378tllr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tllr.values = true := by
  decide +kernel
theorem c1378tll_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1897230063276) c1378tlll c1378tllr (by decide +kernel) c1378tlll_closed c1378tllr_closed
theorem c1378tlrl_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tlrl.values = true := by
  decide +kernel
theorem c1378tlrr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tlrr.values = true := by
  decide +kernel
theorem c1378tlr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 553232181) c1378tlrl c1378tlrr (by decide +kernel) c1378tlrl_closed c1378tlrr_closed
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1897183946188) c1378tll c1378tlr (by decide +kernel) c1378tll_closed c1378tlr_closed
theorem c1378trll_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378trll.values = true := by
  decide +kernel
theorem c1378trlr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378trlr.values = true := by
  decide +kernel
theorem c1378trl_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19035704677) c1378trll c1378trlr (by decide +kernel) c1378trll_closed c1378trlr_closed
theorem c1378trrl_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378trrl.values = true := by
  decide +kernel
theorem c1378trrr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378trrr.values = true := by
  decide +kernel
theorem c1378trr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70307531498) c1378trrl c1378trrr (by decide +kernel) c1378trrl_closed c1378trrr_closed
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70464818390) c1378trl c1378trr (by decide +kernel) c1378trl_closed c1378trr_closed
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 120928321) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 751424677
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337cfc0304ccdf0f00fc00c3c3000f0cfc
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfbc3333cc33ef0c8c3ef0f8f3e
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 1135424677
noncomputable def c1380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3430320c33403cd03f340cfc00304003c000c00cf0003f003c1
noncomputable def c1380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff33ffcc3cf30cfccf3f30fcf8f0330c0f8033e03cf830f3
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1380t⟩
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380tl.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380tr.values = true := by
  decide +kernel
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 6319360677
noncomputable def c1381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f033f0cccfef3c8c3ef3f8c32fff00c10ff003000f00fc3ff0cf2
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1381t⟩
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  decide +kernel
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 12719360677
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc8c3e03c8c323cc8cf203040fc0ff003c00c03f00cf03c1
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf3c3cc0ff03ff0fffcff33f3cc03333f8ffef0cc00f
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 25519360677
noncomputable def c1383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83c130c83f203f03fc00c03f000f00c1
noncomputable def c1383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbc330fcccff
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1383t⟩
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tl.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tr.values = true := by
  decide +kernel
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 8943360677
noncomputable def c1384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfc03f0cfc0ff033c3cf0c3c00c003cf0f3f3c
noncomputable def c1384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff3fbc33f03cc3ef0f8cf230cbc32f3c8cfe
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1384t⟩
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tl.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tr.values = true := by
  decide +kernel
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 11503360677
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33e3fc8c3e3cc8c320cc8cf203040fc0ff003c00c00f00cf03c1
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333fc0ffc3fccf3fcccf3f3cfc3333f8ffefccfff3
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 21743360677
noncomputable def c1386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff0ffcfff0cfc00c003c03f3cfc
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfe30fbc3e33fbc33
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1386t⟩
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tl.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 24303360677
noncomputable def c1387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30f83fef0cc0c100c003c03f0c32
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1387t⟩
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  decide +kernel
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 825032677
noncomputable def c1388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c3040fc00c003cc0f30fc
noncomputable def c1388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333cccc3e03370cd30c8333
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1388t⟩
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tl.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tr.values = true := by
  decide +kernel
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 2623384677
noncomputable def c1389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e033c00d00c8c3203f00c100c00f000f03c1
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1389t⟩
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  decide +kernel
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 18495360677
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30fbc0330fc0c100c003c03f0c32
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 19135360677
noncomputable def c1391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f8c3e33f80c100c003c03f0c32
noncomputable def c1391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1391t⟩
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tl.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tr.values = true := by
  decide +kernel
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 447544677
noncomputable def c1392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80cd0f3433c00c033000f00c1
noncomputable def c1392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe030c33e33c8ff200f80fe
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1392t⟩
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tl.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tr.values = true := by
  decide +kernel
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 575544677
noncomputable def c1393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83cd30c80c100c003c0cf00cd
noncomputable def c1393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe030c33e33c8ff200f80fe
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1393t⟩
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tl.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tr.values = true := by
  decide +kernel
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 20489152677
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3070fcc00403c00c00f0c3c00fc
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3230380cd0f073c13f070cd
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 20521152677
noncomputable def c1395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3040fcc3f3c01c3c003c00c303003c303c
noncomputable def c1395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0cd30c8c3e3f07fc1f3043c1cf040cd
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1395t⟩
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tl.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tr.values = true := by
  decide +kernel
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 23049152677
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c3070fc00c003c03f3001
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f23038c323f040cdc3340f2
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 23081152677
noncomputable def c1397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f307c0103070c1c0f00fc00c303000f30fc
noncomputable def c1397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f2c3c8c3e03370cdcf04fc1ff04c32
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1397t⟩
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  decide +kernel
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 24706752677
noncomputable def c1398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80cd0f3433c00c033000f00c1
noncomputable def c1398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3c333c8ff2030c03f
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1398t⟩
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tl.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tr.values = true := by
  decide +kernel
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 24834752677
noncomputable def c1399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83cd30c80c100c003c0cf00cd
noncomputable def c1399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3c333c8ff2030c03f
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1399t⟩
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tl.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tr.values = true := by
  decide +kernel
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 2768677
noncomputable def c1400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc83cd30c8f320cf00c100c033000f00cd
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1400t⟩
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  decide +kernel
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 79576677
noncomputable def c1401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01c3f0301cc0403c00c00f0c3c00fc
noncomputable def c1401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c334c323038fc1c3043c1cf040cd
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1401t⟩
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  decide +kernel
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 143576677
noncomputable def c1402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c040010c0730100f00fc00c00f0c3c30fc
noncomputable def c1402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c334c323038fc1c3043c1cf040cd
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1402t⟩
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tl.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tr.values = true := by
  decide +kernel
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 207576677
noncomputable def c1403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304301cc04f0100f00fc00c00f0c3c30fc
noncomputable def c1403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300c8c3230380cd0f073c13f070cd
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1403t⟩
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  decide +kernel
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 271576677
noncomputable def c1404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304301cc04f0100f00fc00c00f0c3c30fc
noncomputable def c1404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300330c8c0e000c0cd0f073c13f070cd
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1404t⟩
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tl.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tr.values = true := by
  decide +kernel
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 399576677
noncomputable def c1405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0030f040cd30c80fc0c040f000c0c3000f00c1
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1405t⟩
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  decide +kernel
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 463576677
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc040fcc3f0c01c3c003c00c303003c303c
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00c0cdc334c320f073c103070c13304fc1
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 527576677
noncomputable def c1407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00c3c10334c3203f030100c00f000f00c1
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1407t⟩
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  decide +kernel
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 719576677
noncomputable def c1408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070fc0c07301c3c003c00c0c3003c00fc
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c334c323038fc1c3043c1cf040cd
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1408t⟩
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tl.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 783576677
noncomputable def c1409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc040fcc3f0c01c3c003c00c303003c303c
noncomputable def c1409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc0cdc334c320f073c103070c13304fc1
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1409t⟩
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tl.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tr.values = true := by
  decide +kernel
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 847576677
noncomputable def c1410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01c3f0301cc0403c00c00f0c3c00fc
noncomputable def c1410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c334c323038fc1c3043c1cf040cd
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1410t⟩
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tl.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tr.values = true := by
  decide +kernel
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 911576677
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f010304301cc04f0100f00fc00c00f0c3c30fc
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0ccc32303b033ff040cd0f073c13f070cd
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 1103576677
noncomputable def c1412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070fc0c0730100f303c00c00f0c3c00fc
noncomputable def c1412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf0cd30c8c0ecf04fc1c304cc10f040cd
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1412t⟩
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tl.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tr.values = true := by
  decide +kernel
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 111576677
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c07f01c3f0301cc0403cc0f00f000c3030c3c00fc
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc0303370cd30cb3c13f07cc1c304cc10f07fc1
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 175576677
noncomputable def c1414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf01fc070010c0730100f00fc00c00f0c3c30fc
noncomputable def c1414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f0cd30c8c3e3f07fc1c3043c1cf040cd
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1414t⟩
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tl.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tr.values = true := by
  decide +kernel
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 239576677
noncomputable def c1415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc040c10c073013c0703c03f30f000c00f000f30fc
noncomputable def c1415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc03c33703230c8fc1ff043c13307cc1cf040cd
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1415t⟩
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tl.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tr.values = true := by
  decide +kernel
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 303576677
noncomputable def c1416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f010304301cc04f0100f00fc00c00f0c3c30fc
noncomputable def c1416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003f00cc3230f8003ff040cd0f073c13f070cd
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1416t⟩
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tl.values = true := by
  decide +kernel
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tr.values = true := by
  decide +kernel
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 495576677
noncomputable def c1417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc03033400d3034c3203040010c0403c00c00f003f03c1
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1417t⟩
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  decide +kernel
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 559576677
noncomputable def c1418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef00c3c10334c3203f030100c00f000f00c1
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1418t⟩
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  decide +kernel
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093
