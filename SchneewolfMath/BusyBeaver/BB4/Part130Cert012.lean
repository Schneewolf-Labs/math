import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c1363M : Machine 4 := unpackMachine4 791051217
noncomputable def c1363tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc0c0f0333c0c330000c0c030330c0cf30
noncomputable def c1363tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3043f01003043c01000043001030043301
noncomputable def c1363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c1363tll c1363tlr
noncomputable def c1363tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cc0c33003cc0f0e03038030e000cc03020fc3400020f03433c10ff04300d0cc34000e
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1363t⟩
theorem c1363tll_closed : every (GhostNGram.checkLocal c1363M c1363S 2) c1363tll.values = true := by
  decide +kernel
theorem c1363tlr_closed : every (GhostNGram.checkLocal c1363M c1363S 2) c1363tlr.values = true := by
  decide +kernel
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 2) c1363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c1363tll c1363tlr (by decide +kernel) c1363tll_closed c1363tlr_closed
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 2) c1363tr.values = true := by
  decide +kernel
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 2) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 794251217
noncomputable def c1364t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc030200c3803330c304300d000c0c030003040c02
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1364t⟩
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364t.values = true := by
  decide +kernel
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 797451217
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c10fc0400c10f004cff00c0043301333c0cf30303c0cc30000c0c03030cc0c3f0
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3030cc00f303c380c0e00c38003300c08330d0fc34300d0cf043fc10f034000e
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 803851277
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc10330c010304cf000c303030c000c
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc33e00cc30203343cd000803e
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 803851477
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cd30340cdc304c010304cc1c0f0cf000f0c3000c3030f0c00fc
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3ccf8c3e0cfb03300fb3023c08c020f373cd0c0b03e
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 807051217
noncomputable def c1368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3020cf8cc100c30300304c0d
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1368t⟩
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  decide +kernel
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 2090251217
noncomputable def c1369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f03cf0f30cf8f02330b33e0c08cc130340c100c3030c307302
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1369t⟩
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  decide +kernel
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 3370251217
noncomputable def c1370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30083023034002c0080c1c30400100c30303004cc1
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3c03c033c0cc0f3c0f833e3c08cc200fb33e
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1370t⟩
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tl.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 4650251217
noncomputable def c1371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc08c0d0008c0203070c100c30303004cc1
noncomputable def c1371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f03303cf0f30cfb33e330803ec0f8033
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1371t⟩
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  decide +kernel
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 5930251217
noncomputable def c1372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08c0d300830203070c100c30303004cc1
noncomputable def c1372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f03303cf0f30cfb33e330803ec0f8033
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1372t⟩
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  decide +kernel
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 9770251217
noncomputable def c1373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08c0d300830203070c100c30303004cc1
noncomputable def c1373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc0cc0f3c3cc33e330803ec0fb33e
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1373t⟩
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tl.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tr.values = true := by
  decide +kernel
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 11050251217
noncomputable def c1374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08c0d300830203070c100c30303004cc1
noncomputable def c1374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc0cc0f3c3cc33e330803ec0fb33e
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1374t⟩
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tl.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tr.values = true := by
  decide +kernel
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 12330251217
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f02cc08f02f008c0d300830233040c1c304c0100c3030f007cc1
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f03cf0f330cff3ec0cfc33ccfbc3e0cfb03ef30803e30f8f3e
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 16170251217
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08c0d300830203070c100c30303004cc1
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc0cc0f3c3cc33e330803ec0fb33e
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 17450251217
noncomputable def c1377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08c0d300830203070c100c30303004cc1
noncomputable def c1377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc0cc0f3c3cc33e330803ec0fb33e
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1377t⟩
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tl.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tr.values = true := by
  decide +kernel
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 18730251217
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f02cc08f02f008c0d300830233040c1c304c0100c3030f007cc1
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf03f30cff3ec0cc0f3ccfbc3e0cfb03ef30803e30f8f3e
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 22570251217
noncomputable def c1379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccc20cf80f33304c0d00c30300304302
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1379t⟩
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  decide +kernel
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 23850251217
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccc20cf80f33304c0d00c30300304302
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 25130251217
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08c0df034cc100c30300307cc1
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccf3f3cff3ef30833e3cf80f3
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 813451217
noncomputable def c1382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fcf833e3cf80f3f037cc130340c100c30303304302
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1382t⟩
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  decide +kernel
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 819851297
noncomputable def c1383tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3350b755720cd40dd55c8935037557200000dd589800000000600cd40000180935000006000002dd5898
noncomputable def c1383tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x449a00010340003ab1201019a00010364d4556e954335001ba5524d4006e954335155ba5500000003201
noncomputable def c1383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2530857539016) c1383tll c1383tlr
noncomputable def c1383trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x190c080668dd5445019ab7551151268dd542d449a000dc84066baab721449aeaadc85126add542d
noncomputable def c1383trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a24eaadaec0033ab16936a24000daeda89556eab6000c01baad9a89006eab6000d55baad80030003693
noncomputable def c1383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90325762) c1383trl c1383trr
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27514648353) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5baa3755d58d56e00dceaac0018000), (unpackWindows 7 3 5 0xd44912680cd935066a00030000), c1383t⟩
theorem c1383tll_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tll.values = true := by
  decide +kernel
theorem c1383tlr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tlr.values = true := by
  decide +kernel
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2530857539016) c1383tll c1383tlr (by decide +kernel) c1383tll_closed c1383tlr_closed
theorem c1383trl_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383trl.values = true := by
  decide +kernel
theorem c1383trr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383trr.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90325762) c1383trl c1383trr (by decide +kernel) c1383trl_closed c1383trr_closed
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27514648353) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 819851397
noncomputable def c1384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3040c13307c01c3333ccfc0730ccfc300c03c0030c0c3330c3c00cc
noncomputable def c1384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccc0f330cc33e3cf83330c08ccd3f34c0d3f07fc13c34c3e
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1384t⟩
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tl.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tr.values = true := by
  decide +kernel
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 819851597
noncomputable def c1385tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1356006f7c84d58000df2235600037c8cd58000df200003e5fea400000000600d1500001800000397ee600033e5fec4
noncomputable def c1385tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf97fb923563def7c8cd58f7bdf233560def7c8cd5801bdf213560def7c88d5837bdf213563def7c8
noncomputable def c1385tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2428267591624) c1385tlll c1385tllr
noncomputable def c1385tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32013454f7cb7f00963df2dfc0658f7cb7f00960df2dfc025801cb7f01960072dfc345437cb7f01960df2dfc
noncomputable def c1385tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x66a37be4c409a8def931346a37be4c4d1a806f93101a200014340688003929026a01be4c419a806f931
noncomputable def c1385tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79655425) c1385tlrl c1385tlrr
noncomputable def c1385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 898990812668) c1385tll c1385tlr
noncomputable def c1385trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd1a8df266d346a01c99b419a807266d026a37c99b4068be5f55d346af7be4c419abdef93101a2397d57409a807266d
noncomputable def c1385trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x190c08004be5f6750032f97d9d40048e5f675026af7c99b4d1abdf266d066af7c99b400c8e5f675
noncomputable def c1385trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 110207379053) c1385trll c1385trlr
noncomputable def c1385trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x12ff520c068bdf2fd60032f7cbf5800c8df2fd6000c01cbf180048df2fd601a237cbf58004bdf2fd6
noncomputable def c1385trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x32f96eacc00c8e5bab30012f96eacc068be5baab000d2fde24c0004bfdc9b01a2396eaac0048e5bab3
noncomputable def c1385trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805320851) c1385trrl c1385trrr
noncomputable def c1385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 133055234) c1385trl c1385trr
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41538222385) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf97c72fcbf77be437c80393def1bde01bc0018000), (unpackWindows 8 3 5 0x320cd4d1a813501a200240030000), c1385t⟩
theorem c1385tlll_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tlll.values = true := by
  decide +kernel
theorem c1385tllr_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tllr.values = true := by
  decide +kernel
theorem c1385tll_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2428267591624) c1385tlll c1385tllr (by decide +kernel) c1385tlll_closed c1385tllr_closed
theorem c1385tlrl_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tlrl.values = true := by
  decide +kernel
theorem c1385tlrr_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tlrr.values = true := by
  decide +kernel
theorem c1385tlr_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79655425) c1385tlrl c1385tlrr (by decide +kernel) c1385tlrl_closed c1385tlrr_closed
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 898990812668) c1385tll c1385tlr (by decide +kernel) c1385tll_closed c1385tlr_closed
theorem c1385trll_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385trll.values = true := by
  decide +kernel
theorem c1385trlr_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385trlr.values = true := by
  decide +kernel
theorem c1385trl_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 110207379053) c1385trll c1385trlr (by decide +kernel) c1385trll_closed c1385trlr_closed
theorem c1385trrl_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385trrl.values = true := by
  decide +kernel
theorem c1385trrr_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385trrr.values = true := by
  decide +kernel
theorem c1385trr_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805320851) c1385trrl c1385trrr (by decide +kernel) c1385trrl_closed c1385trrr_closed
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 133055234) c1385trl c1385trr (by decide +kernel) c1385trl_closed c1385trr_closed
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41538222385) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 823051217
noncomputable def c1386tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc133fc000c10c304ccf0000c0c030303c0c3f0
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf300cf80f3e003cc3f0d0ff04300d0cc340302
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1386t⟩
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tl.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 3386251217
noncomputable def c1387t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c0cc200cf800f30c304300d000c0c030003040302
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1387t⟩
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387t.values = true := by
  decide +kernel
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 4666251217
noncomputable def c1388t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c00f30003c033e03308003e000cc03020c0340002003040030300c030010c30400c2
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1388t⟩
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388t.values = true := by
  decide +kernel
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 5946251217
noncomputable def c1389t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c0cc200cf800f30c304300d000c0c030003040302
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1389t⟩
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389t.values = true := by
  decide +kernel
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 8506251217
noncomputable def c1390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c10f304cff0333c0c3f000304c33033cc00c30000c0c030330c0c0f0
noncomputable def c1390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c00f300cf80f3e033cc3f0d00c083c0d0ff04300d0cc340cc2
noncomputable def c1390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c1390tl c1390tr
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1390t⟩
theorem c1390tl_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tl.values = true := by
  decide +kernel
theorem c1390tr_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tr.values = true := by
  decide +kernel
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c1390tl c1390tr (by decide +kernel) c1390tl_closed c1390tr_closed
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 9786251217
noncomputable def c1391tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x4ccf030fc0cff030cc0cf30000c0c030330c0c0f0
noncomputable def c1391tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc10c3043cc10cf043f01030043c010cc0400c1
noncomputable def c1391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c1391tll c1391tlr
noncomputable def c1391trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3e003080cc2000f800020f034330d0fc340302
noncomputable def c1391trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0003c0c0f00c3c00f303cf80033030cc0cf3
noncomputable def c1391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1391trl c1391trr
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1391t⟩
theorem c1391tll_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tll.values = true := by
  decide +kernel
theorem c1391tlr_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tlr.values = true := by
  decide +kernel
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c1391tll c1391tlr (by decide +kernel) c1391tll_closed c1391tlr_closed
theorem c1391trl_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391trl.values = true := by
  decide +kernel
theorem c1391trr_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391trr.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1391trl c1391trr (by decide +kernel) c1391trl_closed c1391trr_closed
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 11066251217
noncomputable def c1392t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc030f03308033e00ccc300d0300800c1000c0c0300c3040302
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1392t⟩
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392t.values = true := by
  decide +kernel
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 12346251217
noncomputable def c1393tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff0303c0ccf030fc0c330000c0c030330c0cf30
noncomputable def c1393tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff043cc10cf0400c10f00433010fc0430c1
noncomputable def c1393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c1393tll c1393tlr
noncomputable def c1393trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33e03308003e030f803020f034330d0fc3400c2
noncomputable def c1393trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c0c0f00c3c0cf3000cc0c33003cc000f
noncomputable def c1393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c1393trl c1393trr
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1393t⟩
theorem c1393tll_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tll.values = true := by
  decide +kernel
theorem c1393tlr_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tlr.values = true := by
  decide +kernel
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c1393tll c1393tlr (by decide +kernel) c1393tll_closed c1393tlr_closed
theorem c1393trl_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393trl.values = true := by
  decide +kernel
theorem c1393trr_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393trr.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c1393trl c1393trr (by decide +kernel) c1393trl_closed c1393trr_closed
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 16186251217
noncomputable def c1394t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc0cc200cf800f30c304300d000c0c030003040302
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1394t⟩
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394t.values = true := by
  decide +kernel
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 17466251217
noncomputable def c1395tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c2cc308300dcc00803020030430c1000c0c030cc00730c1
noncomputable def c1395tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfc00f3300fc033f00cf8c33e0f30b3cc2300f8c033
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1395t⟩
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395tl.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395tr.values = true := by
  decide +kernel
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 18746251217
noncomputable def c1396tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc01b26b80e8806c9ae00000190c09d1580036218c56000d8840000d9371a8c560001034065800040d745600010362b4000018000000000600cb400001800000000c8040658003621
noncomputable def c1396tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1d3ad6b180e8ceb5ac67462c9d6b180073275ac603a2c9d6b1a318b275ac67462364eb180070d93ac603a2364eb180004eb573a8c6201b26b8000327573a00015ad5cea3188d93ac6
noncomputable def c1396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1999441938862) c1396tll c1396tlr
noncomputable def c1396trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8c6201b233c0070d938d703a201b233e31880035b3001c01b233dd18806c8cf03a2000d6ce318d6b5ac6000c000d64c0e8d6b5ac68c633ad6b1800756b5ac674635ad6b19d1880035b3
noncomputable def c1396trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x74635ad635e318d6b58d7001d5ad635dd18ceb58d78c633ad635c0e8d6b58d7001d3ad635dd18b2758d78c62c9d635c00732758d77462364e35e3188d938d703a2c9d635c0e8ceb58d7
noncomputable def c1396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62425479383) c1396trl c1396trr
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1999524027078) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x15ad675ab2751b2601b00018000), (unpackWindows 9 3 5 0x463174620744007462b7456032c0030000), c1396t⟩
theorem c1396tll_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tll.values = true := by
  decide +kernel
theorem c1396tlr_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tlr.values = true := by
  decide +kernel
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1999441938862) c1396tll c1396tlr (by decide +kernel) c1396tll_closed c1396tlr_closed
theorem c1396trl_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396trl.values = true := by
  decide +kernel
theorem c1396trr_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396trr.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62425479383) c1396trl c1396trr (by decide +kernel) c1396trl_closed c1396trr_closed
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1999524027078) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 22586251217
noncomputable def c1397tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c10ff0400c10c3040cc1333c0c3f0000c0c030303c0cff0
noncomputable def c1397tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc00f3033cc033f03308033e0cc343f0d00c080f3e
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1397t⟩
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tl.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tr.values = true := by
  decide +kernel
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 23866251217
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc0cc200cf800f30c304300d000c0c030003040302
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 25146251217
noncomputable def c1399tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03430c10cf043fc130fc0cff0000c0c030303c000c1
noncomputable def c1399tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f003cc0cf300cfc033e0fc340302033080f3e
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1399t⟩
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tl.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tr.values = true := by
  decide +kernel
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 829451217
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0400c10c304c3f0000c0c030303c0cff0
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc0f3e003cc03020c034330d0fc34033e
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 778259217
noncomputable def c1401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008c0d00080c100c300130070c1
noncomputable def c1401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cf00ecc08f020038033
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1401t⟩
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  decide +kernel
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 787859217
noncomputable def c1402tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc04c010c0400100c303030c3001
noncomputable def c1402tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33430d3c3400d03070c13304c0d
noncomputable def c1402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1402tll c1402tlr
noncomputable def c1402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf33303cf033cc380330ccf00e3c0800e0c08002c008c02cc0830e
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1402t⟩
theorem c1402tll_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tll.values = true := by
  decide +kernel
theorem c1402tlr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tlr.values = true := by
  decide +kernel
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1402tll c1402tlr (by decide +kernel) c1402tll_closed c1402tlr_closed
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tr.values = true := by
  decide +kernel
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 8477459217
noncomputable def c1403tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c07c010c07301000700100c303030c0c01
noncomputable def c1403tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd0c34f0d033400d03070c13304c0d
noncomputable def c1403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c1403tll c1403tlr
noncomputable def c1403trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e003b00e303b302c008c020c08f02
noncomputable def c1403trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03cf0f3003c33300cf03330cf333
noncomputable def c1403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1403trl c1403trr
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1403t⟩
theorem c1403tll_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tll.values = true := by
  decide +kernel
theorem c1403tlr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tlr.values = true := by
  decide +kernel
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c1403tll c1403tlr (by decide +kernel) c1403tll_closed c1403tlr_closed
theorem c1403trl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403trl.values = true := by
  decide +kernel
theorem c1403trr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403trr.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1403trl c1403trr (by decide +kernel) c1403trl_closed c1403trr_closed
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 21277459217
noncomputable def c1404tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f010307301f0043013c04001c0070f000c00f033c0c01
noncomputable def c1404tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd0c3730d3c3400dc0373c133043c13f04c0d
noncomputable def c1404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1404tll c1404tlr
noncomputable def c1404trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0ecc08f02003b0023008fcd0f373cd0008302
noncomputable def c1404trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fc3cc3f3cfcc333cccf033cc3803330cc0f3
noncomputable def c1404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1404trl c1404trr
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1404t⟩
theorem c1404tll_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tll.values = true := by
  decide +kernel
theorem c1404tlr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tlr.values = true := by
  decide +kernel
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1404tll c1404tlr (by decide +kernel) c1404tll_closed c1404tlr_closed
theorem c1404trl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404trl.values = true := by
  decide +kernel
theorem c1404trr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404trr.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1404trl c1404trr (by decide +kernel) c1404trl_closed c1404trr_closed
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 810259217
noncomputable def c1405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f300fb3023c0b03e300b0c13034c0100c30010304302
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1405t⟩
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  decide +kernel
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 819859217
noncomputable def c1406tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf010304c010c0730133c000100c00f0c3c3001
noncomputable def c1406tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d0334c0d0c3730d3f0400d33043c1cf0700d
noncomputable def c1406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1406tll c1406tlr
noncomputable def c1406trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0200f8c020c0b3023f3400233343cdcf37002
noncomputable def c1406trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3c0cc3330cfb33e00cf333
noncomputable def c1406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1406trl c1406trr
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1406t⟩
theorem c1406tll_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tll.values = true := by
  decide +kernel
theorem c1406tlr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tlr.values = true := by
  decide +kernel
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1406tll c1406tlr (by decide +kernel) c1406tll_closed c1406tlr_closed
theorem c1406trl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406trl.values = true := by
  decide +kernel
theorem c1406trr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406trr.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1406trl c1406trr (by decide +kernel) c1406trl_closed c1406trr_closed
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 2106259217
noncomputable def c1407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08c020c0b30203070c100c30013004c0d
noncomputable def c1407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03cf0f3003f03ec308cc200fb033
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1407t⟩
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tl.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tr.values = true := by
  decide +kernel
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 14906259217
noncomputable def c1408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc008c02c334c0d0334002c304c01030400100c0c30c00400d
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fc0f300cf033c3cccc200f80c2cc08f02c30b03e
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1408t⟩
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tl.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 829459217
noncomputable def c1409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0bc0d300bc0203070c100c30013004c0d
noncomputable def c1409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cf03e3c0bf0200fb033
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1409t⟩
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tl.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tr.values = true := by
  decide +kernel
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 771867217
noncomputable def c1410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3c038f0200380330c08c0dc0080c100c0c01c307302
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1410t⟩
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  decide +kernel
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 775067217
noncomputable def c1411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03303cc00ecc08f02c03b002303400203040300004c01c304302
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1411t⟩
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  decide +kernel
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 778267217
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f300cc0f3003b3023c0b00ec008c0d00080c100c0c01c304302
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 781467217
noncomputable def c1413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3c038f0200380330c08c0dc0080c100c0c01c307302
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1413t⟩
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  decide +kernel
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 787867217
noncomputable def c1414tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0043c30cf0c03001030c30c30000c30030300c0cc30
noncomputable def c1414tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x337300d0f0373c0d0c30730c10030700c130304300d
noncomputable def c1414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c1414tll c1414tlr
noncomputable def c1414trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00383302ccc08000e00c0b030230334c00233008c302
noncomputable def c1414trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cf0333003cf00f330c3b0033c3038030ec0c3b0c33
noncomputable def c1414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c1414trl c1414trr
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0x330ccc00), c1414t⟩
theorem c1414tll_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tll.values = true := by
  decide +kernel
theorem c1414tlr_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tlr.values = true := by
  decide +kernel
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c1414tll c1414tlr (by decide +kernel) c1414tll_closed c1414tlr_closed
theorem c1414trl_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414trl.values = true := by
  decide +kernel
theorem c1414trr_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414trr.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c1414trl c1414trr (by decide +kernel) c1414trl_closed c1414trr_closed
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 791067217
noncomputable def c1415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c304c0d0008c0100c0001c0040c1
noncomputable def c1415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc00e0c0b3023c0b00e
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1415t⟩
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tl.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tr.values = true := by
  decide +kernel
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 794267217
noncomputable def c1416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008002c00b0c100c0c010304c0d
noncomputable def c1416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cf00ecc08f020038033
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1416t⟩
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tl.values = true := by
  decide +kernel
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tr.values = true := by
  decide +kernel
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 2077467217
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0b0020c0b30203070c100c0c01f004c0d
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03cf0f3003f033c038c0e00ccc33
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 8477467217
noncomputable def c1418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0b0cdc008f0d3304c0d03340c13c07f013004030c0c0c30f0070c1
noncomputable def c1418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c00fc03c0f330cc333c3cc0330c3b30ec038f02c30800e303b033
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1418t⟩
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tl.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tr.values = true := by
  decide +kernel
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 14877467217
noncomputable def c1419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30020c08c0d03370cdf0040c100c0c3030070c1
noncomputable def c1419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcc3303cf0f330380333c0800ec03b033
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1419t⟩
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tl.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tr.values = true := by
  decide +kernel
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 21277467217
noncomputable def c1420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c13307f01f004f0103043f0cfc30f000c00f033c0c01
noncomputable def c1420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x302cc08fcd0f373cdc008c0d3c34fc10f073c1ff04ccd
noncomputable def c1420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1420tll c1420tlr
noncomputable def c1420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce00cf0ce3c380ce0f38c0e0c3800ec30b3c2c03b30e
noncomputable def c1420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0fff03fcfcc03f0cfc0f3c3cf33330cc3333ccc3f3
noncomputable def c1420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1420trl c1420trr
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1420t⟩
theorem c1420tll_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tll.values = true := by
  decide +kernel
theorem c1420tlr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tlr.values = true := by
  decide +kernel
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1420tll c1420tlr (by decide +kernel) c1420tll_closed c1420tlr_closed
theorem c1420trl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420trl.values = true := by
  decide +kernel
theorem c1420trr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420trr.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1420trl c1420trr (by decide +kernel) c1420trl_closed c1420trr_closed
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 803867217
noncomputable def c1421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340c100c0c3030070c1
noncomputable def c1421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cc03e0c0b3023c0b03e
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1421t⟩
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tl.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tr.values = true := by
  decide +kernel
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 807067217
noncomputable def c1422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3c0f8f0200f80330c08c0dc0080c100c0c01c307302
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1422t⟩
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  decide +kernel
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 810267217
noncomputable def c1423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cf03e3c0803e00cc302c008c02c30403030040c13037302
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1423t⟩
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  decide +kernel
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 813467217
noncomputable def c1424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0b0020c0b30203070c100c0c01f004c0d
noncomputable def c1424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330cfc3303cfc3e00fb03e30f8033
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1424t⟩
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tl.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tr.values = true := by
  decide +kernel
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 819867217
noncomputable def c1425tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd9cb63a14648000201019f9ce62a0003132d8e8000d2cb63a0067d6598a8019e4ce62a0000565da9800000000600cf5009da98019e02662a0067cb398a8
noncomputable def c1425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x67e72d545019e02755540036731d3d019e4cb5514067cb2d545019e4ed64a40031331d3d00012ed4804067800050d000196c6c640034b31d3d
noncomputable def c1425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1425tll c1425tlr
noncomputable def c1425trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcf56739cb6000ddacbaf8cf55659cb633d44ce72d8cf54b39cb60000d8d8c09ea30004ea633d40000c0800000643020001da90c08cf50099cb6
noncomputable def c1425trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x34bb5793000d96c5f6dea30000483000c000de4c00313b579301b59ce5b18cf50004cf601b55965b1806d13396c601b52ce5b18cf576b2cf6
noncomputable def c1425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 29260093126) c1425trl c1425trr
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27873629525) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x565d013b9ce659c9339acb202665da93b5ed6596c7396cb2d265a00100018000), (unpackWindows 5 3 5 0xcf33d4f5180030000), c1425t⟩
theorem c1425tll_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tll.values = true := by
  decide +kernel
theorem c1425tlr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tlr.values = true := by
  decide +kernel
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1425tll c1425tlr (by decide +kernel) c1425tll_closed c1425tlr_closed
theorem c1425trl_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425trl.values = true := by
  decide +kernel
theorem c1425trr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425trr.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 29260093126) c1425trl c1425trr (by decide +kernel) c1425trl_closed c1425trr_closed
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27873629525) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 823067217
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3020c037300d3000b00c1000c0300100304c0c1
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3c00cc00f3c03cc003e30c083302ccc0b003e
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 2106267217
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf02c008302cc0b0c100c0c010304c0d
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03cf0f3003f03ec308cc200f8033
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 14906267217
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc080cdc33700203070c100c0c303004c0d
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc0f3c3cc03f00fb03e030b0c23308033
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 829467217
noncomputable def c1429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302f0370020c0b0c100c0c010304c0d
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cc033fc0803ec0f80f3
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1429t⟩
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tl.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 771875217
noncomputable def c1430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cf00e3c0800ec0ccc0d0c080c100c0c01c307302
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1430t⟩
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  decide +kernel
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 775075217
noncomputable def c1431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc008c0d00080c100c000130070c1
noncomputable def c1431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cf00ecc08f020038033
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1431t⟩
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tl.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tr.values = true := by
  decide +kernel
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 778275217
noncomputable def c1432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f3c038f0200380330c08c0d00080c100c0c01c307302
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1432t⟩
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  decide +kernel
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 781475217
noncomputable def c1433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f300cc00ec03b033cc08c0d0c080c100c0c01c304f02
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1433t⟩
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  decide +kernel
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 2067875217
noncomputable def c1434t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30003c030230038c03300304300d000c03030cc00400cd
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1434t⟩
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434t.values = true := by
  decide +kernel
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 3347875217
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x203370cd30370c13304f0d3c04c010c04c3000c303000040c1
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fc3cc00fcccf0330ccc0f3cc3b00e0c38f020c0b3020038033
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 4627875217
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x83020334c0d3c370cdc304f010304c3000c30303004cc1
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f03cc333cccf0f300cc30ecc3800e3c080c2c03b033
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 5907875217
noncomputable def c1437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0c08f0d3304c0d0334f010304c3000c303030070c1
noncomputable def c1437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3c0f30ccf333c3cf30e00cf00e3c0800e0c3b033
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1437t⟩
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tl.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tr.values = true := by
  decide +kernel
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 8467875217
noncomputable def c1438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd3304c0d3c34f010304c3000c303030070c1
noncomputable def c1438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30fcccc0f3c3cc30ecc3800ecc08f02c03b033
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1438t⟩
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tl.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tr.values = true := by
  decide +kernel
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 9747875217
noncomputable def c1439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00b0cd0008f0d3304c0d03340c13004f010004030c0c0c30c0070c1
noncomputable def c1439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fc3cc00fcccf0330ccc0f3cc3b00e0c38f020c0b3020038033
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1439t⟩
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tl.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tr.values = true := by
  decide +kernel
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 11027875217
noncomputable def c1440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xb0020334c0d3c370cdc304f010304c3000c30303004cc1
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f03cc333cccf0f300cc30ecc3800ecc08f02c03b033
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1440t⟩
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tl.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 12307875217
noncomputable def c1441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0c08f0d3304c0d0334f010304c3000c303030070c1
noncomputable def c1441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30fcccc0f3c3cf30e00cf00e3c0800e0c3b033
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1441t⟩
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tl.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tr.values = true := by
  decide +kernel
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 14867875217
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3000fc030230038c03300304300d000c03030cc00400cd
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 16147875217
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd3304c0d3c34f010304c3000c303030070c1
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33fcccc0f3c3cc30ecc3800ecc08f02c03b033
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 17427875217
noncomputable def c1444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30083020334c0d3c370cdc304f010304c3000c30303004cc1
noncomputable def c1444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00fc0f3c3cf03fc0cc30ecc3800e3c08cc2c03b333
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1444t⟩
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tl.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tr.values = true := by
  decide +kernel
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 21267875217
noncomputable def c1445tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc013c043f0cfc0ff003c30f000c303030c0cf0
noncomputable def c1445tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f34f0d03370cdcf04fc1c304cc10f04c0d
noncomputable def c1445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1445tll c1445tlr
noncomputable def c1445trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333303cc30ecc3b0333c0800e3f34302cc0b00e
noncomputable def c1445trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0fc33f0fcf3f300ff33f
noncomputable def c1445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1445trl c1445trr
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1445t⟩
theorem c1445tll_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tll.values = true := by
  decide +kernel
theorem c1445tlr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tlr.values = true := by
  decide +kernel
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1445tll c1445tlr (by decide +kernel) c1445tll_closed c1445tlr_closed
theorem c1445trl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445trl.values = true := by
  decide +kernel
theorem c1445trr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445trr.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1445trl c1445trr (by decide +kernel) c1445trl_closed c1445trr_closed
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 22547875217
noncomputable def c1446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd3304c0d3c34f010304c3000c303030070c1
noncomputable def c1446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33fcccc0f3c3cc30ecc3800ecc08f02c03b033
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1446t⟩
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tl.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tr.values = true := by
  decide +kernel
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 23827875217
noncomputable def c1447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0c08f0d3304c0d0334f010304c3000c303030070c1
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc0f3c0cf333c3cf00e0c3b0c23c080c2003b30e
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1447t⟩
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tl.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 25107875217
noncomputable def c1448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd3304c0d3c34f010304c3000c303030070c1
noncomputable def c1448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33fcccc0f3c3cc30ecc3800ecc08f02c03b033
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1448t⟩
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tl.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tr.values = true := by
  decide +kernel
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 791075217
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c304c0d0008c0100c0001c0040c1
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc00e0c0b3023c0b00e
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 794275217
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008002c00b0c100c0c010304c0d
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cf00ecc08f020038033
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 2077475217
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf023034302cc080c100c0c01f0070c1
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03cf0f3003f033c038c0e00ccc33
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 8477475217
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30203370cd30370c13304f0dfc07c013c04c3000c303030040c1
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f003f00f03ccc33cccf0f300cc30ecc3b00e3c0800e303b033
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 14877475217
noncomputable def c1453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc08c0d03370cdf0040c100c0c3030070c1
noncomputable def c1453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc0f3c3cc03f00cf033003b00e3038c33
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1453t⟩
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tl.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tr.values = true := by
  decide +kernel
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 21277475217
noncomputable def c1454tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf01fc04ff03007c0133c03f000c00f0c3c33f0
noncomputable def c1454tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f34f0d33343cdcf04fc1c304cc10f04c0d
noncomputable def c1454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1454tll c1454tlr
noncomputable def c1454trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33cccf30e00cf033c038c0ecc08f02003830e
noncomputable def c1454trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff00ff03fc3cc3f3cfcf33f
noncomputable def c1454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1454trl c1454trr
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1454t⟩
theorem c1454tll_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tll.values = true := by
  decide +kernel
theorem c1454tlr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tlr.values = true := by
  decide +kernel
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1454tll c1454tlr (by decide +kernel) c1454tll_closed c1454tlr_closed
theorem c1454trl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454trl.values = true := by
  decide +kernel
theorem c1454trr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454trr.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1454trl c1454trr (by decide +kernel) c1454trl_closed c1454trr_closed
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 2083875217
noncomputable def c1455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340c100c0c3030070c1
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f3c3cf03ecc08f0200fb033
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1455t⟩
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tl.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 4643875217
noncomputable def c1456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x230340cdc3340c100c0c3030070c1
noncomputable def c1456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cc0f3c3cf03ecc08f0200f8033
noncomputable def c1456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1456tl c1456tr
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1456t⟩
theorem c1456tl_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tl.values = true := by
  decide +kernel
theorem c1456tr_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tr.values = true := by
  decide +kernel
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1456tl c1456tr (by decide +kernel) c1456tl_closed c1456tr_closed
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 14883875217
noncomputable def c1457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340c100c0c3030070c1
noncomputable def c1457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3c3cf03ecc08f0200fb033
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1457t⟩
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tl.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tr.values = true := by
  decide +kernel
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 17443875217
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0230340cdc3340c100c0c3030070c1
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3c3cf03ecc08f0200fb033
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 807075217
noncomputable def c1459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cf03e3c0803ec0ccc0d0c080c100c0c01c307302
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1459t⟩
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  decide +kernel
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 810275217
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3c0f8f0200fb0330c08c0d30080c100c0c01c307302
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 813475217
noncomputable def c1461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf023034302cc080c100c0c01f0070c1
noncomputable def c1461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330cfc3303cfc3e00fb03e30fb033
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1461t⟩
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tl.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tr.values = true := by
  decide +kernel
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 3379875217
noncomputable def c1462tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33043c13c040c1c30400130070f000c00f033c0301
noncomputable def c1462tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd0008ccd0f373cd0c34f0d3f0400d30340cd
noncomputable def c1462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1462tll c1462tlr
noncomputable def c1462trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333cccf33e00cf03300fb03e0c0b3023c0833e
noncomputable def c1462trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf003f00fc3cc3f3cfcc30f
noncomputable def c1462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1462trl c1462trr
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1462t⟩
theorem c1462tll_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tll.values = true := by
  decide +kernel
theorem c1462tlr_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tlr.values = true := by
  decide +kernel
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1462tll c1462tlr (by decide +kernel) c1462tll_closed c1462tlr_closed
theorem c1462trl_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462trl.values = true := by
  decide +kernel
theorem c1462trr_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462trr.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1462trl c1462trr (by decide +kernel) c1462trl_closed c1462trr_closed
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 4659875217
noncomputable def c1463tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33043c13c040c1c3043f0cfc30f000c00f033c0c01
noncomputable def c1463tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c08fcd000830233343cd3f04c0d3c373cd
noncomputable def c1463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1463tll c1463tlr
noncomputable def c1463trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333cccc3fe00cf0330cfb33e0f0803ec0f80fe
noncomputable def c1463trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf003f00fc3cc3f3cfcc30f
noncomputable def c1463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1463trl c1463trr
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1463t⟩
theorem c1463tll_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tll.values = true := by
  decide +kernel
theorem c1463tlr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tlr.values = true := by
  decide +kernel
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1463tll c1463tlr (by decide +kernel) c1463tll_closed c1463tlr_closed
theorem c1463trl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463trl.values = true := by
  decide +kernel
theorem c1463trr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463trr.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1463trl c1463trr (by decide +kernel) c1463trl_closed c1463trr_closed
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 5939875217
noncomputable def c1464tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc133c0c0100c00f0c3c0f01
noncomputable def c1464tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302cf34fcd0c08ccd3f04c0d3c343cd
noncomputable def c1464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1464tll c1464tlr
noncomputable def c1464trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc333cccc0f3ccf803300fb03e0cfb033
noncomputable def c1464trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c30fcfcc00fc03f30f
noncomputable def c1464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1464trl c1464trr
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1464t⟩
theorem c1464tll_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tll.values = true := by
  decide +kernel
theorem c1464tlr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tlr.values = true := by
  decide +kernel
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1464tll c1464tlr (by decide +kernel) c1464tll_closed c1464tlr_closed
theorem c1464trl_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464trl.values = true := by
  decide +kernel
theorem c1464trr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464trr.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1464trl c1464trr (by decide +kernel) c1464trl_closed c1464trr_closed
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 8499875217
noncomputable def c1465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc013c040f0c3c0cf00cc333000c303030c0f30
noncomputable def c1465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f34f0d03370cdcf04fc1c304cc10f04c0d
noncomputable def c1465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1465tll c1465tlr
noncomputable def c1465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333303cc33eccfb0333c0803e3f34302cc0b03e
noncomputable def c1465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfc03c30f0fcf3f3003f30f
noncomputable def c1465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1465trl c1465trr
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1465t⟩
theorem c1465tll_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tll.values = true := by
  decide +kernel
theorem c1465tlr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tlr.values = true := by
  decide +kernel
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1465tll c1465tlr (by decide +kernel) c1465tll_closed c1465tlr_closed
theorem c1465trl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465trl.values = true := by
  decide +kernel
theorem c1465trr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465trr.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1465trl c1465trr (by decide +kernel) c1465trl_closed c1465trr_closed
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 9779875217
noncomputable def c1466tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c133073013c040c133c0c0100c00f0c3c0301
noncomputable def c1466tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b3cd3f340023c34ccdcf04fc130343cd
noncomputable def c1466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1466tll c1466tlr
noncomputable def c1466trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf33e00cf03300fb03e0c0b3023c0833e
noncomputable def c1466trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfcfcf00f03cf0f30fcf30f
noncomputable def c1466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1466trl c1466trr
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1466t⟩
theorem c1466tll_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tll.values = true := by
  decide +kernel
theorem c1466tlr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tlr.values = true := by
  decide +kernel
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1466tll c1466tlr (by decide +kernel) c1466tll_closed c1466tlr_closed
theorem c1466trl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466trl.values = true := by
  decide +kernel
theorem c1466trr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466trr.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1466trl c1466trr (by decide +kernel) c1466trl_closed c1466trr_closed
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 11059875217
noncomputable def c1467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304cf000c00f0c3c0c01
noncomputable def c1467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc020f373cd3f34f0dcf04fc13034ccd
noncomputable def c1467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1467tll c1467tlr
noncomputable def c1467trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ccfb033cccf03ecc08f0200f833e
noncomputable def c1467trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30f0fcf3f3c03c0cf
noncomputable def c1467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1467trl c1467trr
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1467t⟩
theorem c1467tll_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tll.values = true := by
  decide +kernel
theorem c1467tlr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tlr.values = true := by
  decide +kernel
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1467tll c1467tlr (by decide +kernel) c1467tll_closed c1467tlr_closed
theorem c1467trl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467trl.values = true := by
  decide +kernel
theorem c1467trr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467trr.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1467trl c1467trr (by decide +kernel) c1467trl_closed c1467trr_closed
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 16179875217
noncomputable def c1468tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304cf000c00f0c3c0c01
noncomputable def c1468tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf34f0dcf04fc13034ccd
noncomputable def c1468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1468tll c1468tlr
noncomputable def c1468trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ccfb033cccf03ecc08f0200f833e
noncomputable def c1468trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f0fcf3f3c0fc0ff
noncomputable def c1468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1468trl c1468trr
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1468t⟩
theorem c1468tll_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tll.values = true := by
  decide +kernel
theorem c1468tlr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tlr.values = true := by
  decide +kernel
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1468tll c1468tlr (by decide +kernel) c1468tll_closed c1468tlr_closed
theorem c1468trl_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468trl.values = true := by
  decide +kernel
theorem c1468trr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468trr.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1468trl c1468trr (by decide +kernel) c1468trl_closed c1468trr_closed
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 21299875217
noncomputable def c1469tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304ff03004f0133c03f000c00f0c3c33f0
noncomputable def c1469tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3c34ccd0f34fc133043c1cf04c0d
noncomputable def c1469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1469tll c1469tlr
noncomputable def c1469trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33330cfb33ec0cc03e0c0b3023c0b03e
noncomputable def c1469trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff03fc3cc3f3cfcf33f
noncomputable def c1469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1469trl c1469trr
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1469t⟩
theorem c1469tll_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tll.values = true := by
  decide +kernel
theorem c1469tlr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tlr.values = true := by
  decide +kernel
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1469tll c1469tlr (by decide +kernel) c1469tll_closed c1469tlr_closed
theorem c1469trl_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469trl.values = true := by
  decide +kernel
theorem c1469trr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469trr.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1469trl c1469trr (by decide +kernel) c1469trl_closed c1469trr_closed
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 22579875217
noncomputable def c1470tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304cf000c00f0c3c0c01
noncomputable def c1470tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf34f0dcf04fc13034ccd
noncomputable def c1470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1470tll c1470tlr
noncomputable def c1470trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ccfb033cccf03ecc08f0200f833e
noncomputable def c1470trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f0fcf3f3c0fc0ff
noncomputable def c1470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1470trl c1470trr
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1470t⟩
theorem c1470tll_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tll.values = true := by
  decide +kernel
theorem c1470tlr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tlr.values = true := by
  decide +kernel
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1470tll c1470tlr (by decide +kernel) c1470tll_closed c1470tlr_closed
theorem c1470trl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470trl.values = true := by
  decide +kernel
theorem c1470trr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470trr.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1470trl c1470trr (by decide +kernel) c1470trl_closed c1470trr_closed
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 23859875217
noncomputable def c1471tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc133c0c0100c00f0c3c0f01
noncomputable def c1471tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302cf34fcd0c08ccd3f04c0d3c343cd
noncomputable def c1471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1471tll c1471tlr
noncomputable def c1471trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc33eccfb0333f0803e33083c2cf0b03e
noncomputable def c1471trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff03fc3cc3f3cfcf33f
noncomputable def c1471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1471trl c1471trr
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1471t⟩
theorem c1471tll_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tll.values = true := by
  decide +kernel
theorem c1471tlr_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tlr.values = true := by
  decide +kernel
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1471tll c1471tlr (by decide +kernel) c1471tll_closed c1471tlr_closed
theorem c1471trl_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471trl.values = true := by
  decide +kernel
theorem c1471trr_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471trr.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1471trl c1471trr (by decide +kernel) c1471trl_closed c1471trr_closed
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
