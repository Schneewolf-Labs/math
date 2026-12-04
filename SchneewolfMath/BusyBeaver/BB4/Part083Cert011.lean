import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def c1366M : Machine 4 := unpackMachine4 745463367
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c337f0cdf0037f0f13003430cd0c3c40031c00c4f0cc0000030ccfc330f0f1
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f300fccf3fefcff833f300ff8f33efccf8033e303cbc0f20ccf833fe
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 751895367
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80313037c0d3033c0c0003c000030ccc
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cc0f333cc33e00f8c3ef0f8c33
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 751903367
noncomputable def c1368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cccf3f0f80f230f833e30340310037c0c0003c003333c0d
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1368t⟩
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  decide +kernel
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 751911367
noncomputable def c1369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc3333cc33e30fbc3e30cc0f23037c0d3330000f003c0c00c403e
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1369t⟩
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  decide +kernel
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 751975367
noncomputable def c1370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf7c3d3cf40313333ccc30f7f0cf030f0cf300000f003f0030300cc
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333cfcf3fccfc333ccc0f3fcf833e3cf8c3e03c803ef0f8c33
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1370t⟩
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tl.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 751983367
noncomputable def c1371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfdf0f43f130f40fdff33ccc3f33c0c0003c003330031
noncomputable def c1371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff3f3cfc3333cc3f33cfbc3e0cf83f2fff40f230fbf3e
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1371t⟩
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  decide +kernel
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 18627095387
noncomputable def c1372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034ccc00c400d0030c0c0000c00f003c0c
noncomputable def c1372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc03f30ffc3ff0cccf303c803330cc3f3
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1372t⟩
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  decide +kernel
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 18627103387
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f30ffc3f33cc0f2f0cc3f330340310037c0c0003c003333c0d
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 18627175387
noncomputable def c1374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d0cc4c3df3300cc3330031f030cc0f303f000003c000303f0c
noncomputable def c1374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fc3f330fc33f33cc333fccc0f23cf7f3df0cfcf3
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1374t⟩
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tl.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tr.values = true := by
  decide +kernel
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 18627183387
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfdf0f43f130f40fdff33ccc3f33c0c0003c003330031
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffff330fc33f0fcccf3f3cc3f2fff40f2f0ccff3
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 716655427
noncomputable def c1376tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fcfc3f030fc3c0f3f03ccc3f3f0000c0f3c00000000c0003c003303c
noncomputable def c1376tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c800f23c037f00d000cbf0310c0373031c00c430313c0c7300d
noncomputable def c1376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1376tll c1376tlr
noncomputable def c1376trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330ce3c33bc0cec0338c0ce0c338c00ef0038000e303cbc0f2c003800ce
noncomputable def c1376trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f3f0fcc33f3ccfcc03f3c0fccc0f3003cf00f3f03ccc3f3
noncomputable def c1376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c1376trl c1376trr
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1376t⟩
theorem c1376tll_closed : every (GhostNGram.checkLocal c1376M c1376S 2) c1376tll.values = true := by
  decide +kernel
theorem c1376tlr_closed : every (GhostNGram.checkLocal c1376M c1376S 2) c1376tlr.values = true := by
  decide +kernel
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 2) c1376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1376tll c1376tlr (by decide +kernel) c1376tll_closed c1376tlr_closed
theorem c1376trl_closed : every (GhostNGram.checkLocal c1376M c1376S 2) c1376trl.values = true := by
  decide +kernel
theorem c1376trr_closed : every (GhostNGram.checkLocal c1376M c1376S 2) c1376trr.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 2) c1376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c1376trl c1376trr (by decide +kernel) c1376trl_closed c1376trr_closed
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 2) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 726255427
noncomputable def c1377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfc3cf3f3cf0f0cc0f30033c0303300fc03c0000030000c030c0
noncomputable def c1377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3333bcce03c8f0dfc340cef037f31303433130c7c313cc430d
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1377t⟩
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tl.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tr.values = true := by
  decide +kernel
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 729455427
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130c7f3cf303c3c33f3f000303c000003000cc030c0
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cce0fcc0cefc340f2333bc0d0c37f310cc4f313034f0d
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 732655427
noncomputable def c1379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f30c0f3033000003000f003f00
noncomputable def c1379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7c313cc40313cf3f3c33f0c31
noncomputable def c1379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1379tll c1379tlr
noncomputable def c1379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30380f20038032f034f0dfc34332
noncomputable def c1379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcce03cc0ce0c38f0efc38cce
noncomputable def c1379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1379trl c1379trr
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1379t⟩
theorem c1379tll_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tll.values = true := by
  decide +kernel
theorem c1379tlr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tlr.values = true := by
  decide +kernel
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1379tll c1379tlr (by decide +kernel) c1379tll_closed c1379tlr_closed
theorem c1379trl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379trl.values = true := by
  decide +kernel
theorem c1379trr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379trr.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1379trl c1379trr (by decide +kernel) c1379trl_closed c1379trr_closed
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 742255427
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccfef3f80f23037c0d03f8c3133f003130f0000c003c00f0f3c31
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 745455427
noncomputable def c1381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333fbcfe03c8c0df0340fe30c4cfc00c7c000003000f0f3c31
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1381t⟩
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  decide +kernel
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 758255427
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff3cfc0ff3f3cff03c3c33f03c0c303cc0cc00000c003c00fc033c0
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333fbcfe03c8f0dfc340fe3034f31fcc7c3100c4c310cc7c0d
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 761455427
noncomputable def c1383tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4d58054eef19760153bbc8de200014a3176000052865e200014a3178800052865d800014a0004cdf3a9c4d5800014a009a800289400000000401358800050800120116a723760000528
noncomputable def c1383tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1978cdf3bbc8de337ceef31764df3bbc65d937ceef23764df3bbc4d6337ceef31788153bbc0030054eef19788153bbcc5d8054eef13588153bbc8de2054eef13564df3bbc
noncomputable def c1383tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2436858461116) c1383tlll c1383tllr
noncomputable def c1383tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18baa6f8cc026af9be332b1baa6f8ccab2ea9be332ecbaa6f8ccbc6ea9be332f1b800a8cc062e002a332ecb800a8cc003137ceef2acb800a8ccac6e002a33009aaa6f8cc
noncomputable def c1383tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f1b800a9b1062e002a6c6ecb800a9b1026a002a6c6acb800a9b1ac6e002a6c400000022810000a9bf096f1bbe6f8ccbb2ef9be332b1bbe6f8cc062ef9be3300003e6fc25
noncomputable def c1383tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2940910106828) c1383tlrl c1383tlrr
noncomputable def c1383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3399682571196) c1383tll c1383tlr
noncomputable def c1383trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9a800a645ab2e0029916f1bbe6f9b1bb2ef9be6c6b1bbe6f9b1062ef9be6c418baa6f9b1026af9be6c6b1baa6f9b1ab2ea9be6c6ecbaa6f9b1bc6ea9be6c6acbbe6f9b1
noncomputable def c1383trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ecbbe6f645ac6ef9bd91409abe6f645bc6ea9bd91418baa6f645ab2ef9bd916acbaa6f645bb2ea9bd91418b800a645ac6e0029916f1b800a645026aa9bd916b1baa6f645
noncomputable def c1383trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3215722587717) c1383trll c1383trlr
noncomputable def c1383trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x135881537de65e2054df7a37601537de4d58054df7997601537dec5d8054df780004df33820012054df580003e6f9e1062ef9bd9140002a6f9e100000114e08004cdf37d6
noncomputable def c1383trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8a74830000f99d20f178cdf37de65e337cdf7a378cdf37de003137cdf7a3764df37dec5d937cdf793564df37dec5e2054df7800c01537de65d937cdf79358cdf37de
noncomputable def c1383trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437529548766) c1383trrl c1383trrr
noncomputable def c1383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237262849605) c1383trl c1383trr
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41517775281) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9be6054df37aa6f001401140010000), (unpackWindows 17 3 5 0x18062f78deb1bdd97ab2e04d7178c6f165e29ac717646ec65d89ab00048000), c1383t⟩
theorem c1383tlll_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tlll.values = true := by
  decide +kernel
theorem c1383tllr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tllr.values = true := by
  decide +kernel
theorem c1383tll_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2436858461116) c1383tlll c1383tllr (by decide +kernel) c1383tlll_closed c1383tllr_closed
theorem c1383tlrl_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tlrl.values = true := by
  decide +kernel
theorem c1383tlrr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tlrr.values = true := by
  decide +kernel
theorem c1383tlr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2940910106828) c1383tlrl c1383tlrr (by decide +kernel) c1383tlrl_closed c1383tlrr_closed
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3399682571196) c1383tll c1383tlr (by decide +kernel) c1383tll_closed c1383tlr_closed
theorem c1383trll_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383trll.values = true := by
  decide +kernel
theorem c1383trlr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383trlr.values = true := by
  decide +kernel
theorem c1383trl_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3215722587717) c1383trll c1383trlr (by decide +kernel) c1383trll_closed c1383trlr_closed
theorem c1383trrl_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383trrl.values = true := by
  decide +kernel
theorem c1383trrr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383trrr.values = true := by
  decide +kernel
theorem c1383trr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437529548766) c1383trrl c1383trrr (by decide +kernel) c1383trrl_closed c1383trrr_closed
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237262849605) c1383trl c1383trr (by decide +kernel) c1383trl_closed c1383trr_closed
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41517775281) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 764655427
noncomputable def c1384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c4ffcfff0031f0f0cfc0003000f003cfc
noncomputable def c1384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe03f8cfef0340f20fcbcfe
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1384t⟩
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tl.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tr.values = true := by
  decide +kernel
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 8387063427
noncomputable def c1385tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf300fc0ff03f000003c000c00cc0
noncomputable def c1385tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3331fff0031c0c7cfc3cf3f3c33f0ffc
noncomputable def c1385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1385tll c1385tlr
noncomputable def c1385trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20c34f0dfc34c0dc3c43f1cfc7c0d
noncomputable def c1385trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3fff2f3c83f23fc83f3
noncomputable def c1385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1385trl c1385trr
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1385t⟩
theorem c1385tll_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tll.values = true := by
  decide +kernel
theorem c1385tlr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tlr.values = true := by
  decide +kernel
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1385tll c1385tlr (by decide +kernel) c1385tll_closed c1385tlr_closed
theorem c1385trl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385trl.values = true := by
  decide +kernel
theorem c1385trr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385trr.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1385trl c1385trr (by decide +kernel) c1385trl_closed c1385trr_closed
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 9667063427
noncomputable def c1386tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3c3cfcf3cc00003c00fc03fc0
noncomputable def c1386tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c733103c70313ff3ffc00c4331
noncomputable def c1386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1386tll c1386tlr
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3fff20fc8ff20fcccf2fc340f20c373f13037c0d3c37cf2
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1386t⟩
theorem c1386tll_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tll.values = true := by
  decide +kernel
theorem c1386tlr_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tlr.values = true := by
  decide +kernel
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1386tll c1386tlr (by decide +kernel) c1386tll_closed c1386tlr_closed
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 21187063427
noncomputable def c1387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc4031c0c4ffcf3f03fcfff3f3cff03c3cf300000f003f000f00cfc
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfffffcbcf23fc83f303c8f0dfc34c0dc3c73f1f034cf2
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1387t⟩
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tl.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 22467063427
noncomputable def c1388t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff3c3c803f303f3400cd00f3400f2000340031f00c4f03c00003f0000c3f0f00d
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1388t⟩
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388t.values = true := by
  decide +kernel
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 707095427
noncomputable def c1389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf20fccc0d00c400df034c3cf0f3c000000c0000f0cfc
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1389t⟩
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  decide +kernel
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 707103427
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc0df0340f233f00310003c00f0f000d
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 710311427
noncomputable def c1391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc4303c3c0f030fc3c003f00000000c0000c000003c
noncomputable def c1391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc300e0033800f3000c800f200034300d3c034000e
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1391t⟩
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tl.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tr.values = true := by
  decide +kernel
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 716711427
noncomputable def c1392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200c4c0df037c3c0003c0030f0cfc
noncomputable def c1392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccf3f3cfc0e03c800e30380f3
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1392t⟩
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tl.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tr.values = true := by
  decide +kernel
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 726311427
noncomputable def c1393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdf0f0cfc00c403c0000c00f000c3c
noncomputable def c1393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc0e03cc00ef03403203c8c0e
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1393t⟩
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tl.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tr.values = true := by
  decide +kernel
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 729511427
noncomputable def c1394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc0e03cc00e00c80f23038c0d00c400df0f0000f000c3c33f3c0d
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1394t⟩
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  decide +kernel
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 732711427
noncomputable def c1395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0380f3003803203c8c0e3034cfc00c4c3c0003c00f0f3c0d
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1395t⟩
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  decide +kernel
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 742311427
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34cfc00c4c3c0000c00f003c3c
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc3e03cc03ef03403203c8c3e
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 745511427
noncomputable def c1397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034c31f0c4cfc0003c00f0f0031
noncomputable def c1397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfef3fbc3e03c803e30f80fe
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1397t⟩
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  decide +kernel
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 751911427
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc3f3f0f803e30f8c33f0340313037c3c0003c0033f00f2
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 758311427
noncomputable def c1399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc33f3c3c3cf3f3c0303cc00003c00fc00c3c
noncomputable def c1399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0fcc0f200f8c3ef034f0d00c43313037f0d
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1399t⟩
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tl.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tr.values = true := by
  decide +kernel
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 761511427
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303403103c4ffc33f3cfcfff0f3c30f3c3cf300000f003f00ff03f3c
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff3e03cc33e30fbc3e3cf83f20cc80f23334f0dfc340cdf33403e
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 764711427
noncomputable def c1401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d03cbffc00c4c0d33f3cfc0003c00f0f0ffc
noncomputable def c1401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe03f8cfe00f8c3ef0fbcfe
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1401t⟩
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  decide +kernel
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 8387119427
noncomputable def c1402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7c3c33f003c0000c00f000c3c
noncomputable def c1402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c0333037c0d03c83f3
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1402t⟩
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tl.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tr.values = true := by
  decide +kernel
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 9667119427
noncomputable def c1403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f00cfc0d03c83f30034cfc00c7c000000c00f0f0c0d
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1403t⟩
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  decide +kernel
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 21187119427
noncomputable def c1404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc33f3c3c3cf3f3c0303cc00003c00fc00c3c
noncomputable def c1404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc0f20fcc03ff034f0d00c43313037f0d
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1404t⟩
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tl.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tr.values = true := by
  decide +kernel
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 22467119427
noncomputable def c1405tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc03303cc03f00f000000c00f003f00
noncomputable def c1405tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c4ffcfcf0cfcf3f3ffc
noncomputable def c1405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1405tll c1405tlr
noncomputable def c1405trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23337ccd03cbf0df03430d3c340cd
noncomputable def c1405trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f0ccc3f300ffc3f
noncomputable def c1405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1405trl c1405trr
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1405t⟩
theorem c1405tll_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tll.values = true := by
  decide +kernel
theorem c1405tlr_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tlr.values = true := by
  decide +kernel
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1405tll c1405tlr (by decide +kernel) c1405tll_closed c1405tlr_closed
theorem c1405trl_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405trl.values = true := by
  decide +kernel
theorem c1405trr_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405trr.values = true := by
  decide +kernel
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1405trl c1405trr (by decide +kernel) c1405trl_closed c1405trr_closed
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 726343427
noncomputable def c1406tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff03cc03f03f000003c000c00cc0
noncomputable def c1406tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ffcfff0cfc0cf0f3cfcf3cfc
noncomputable def c1406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1406tll c1406tlr
noncomputable def c1406trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f4ff1fcc4cf1f3c7ff1
noncomputable def c1406trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfceff3bccefcf40f233383ce
noncomputable def c1406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1406trl c1406trr
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1406t⟩
theorem c1406tll_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tll.values = true := by
  decide +kernel
theorem c1406tlr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tlr.values = true := by
  decide +kernel
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1406tll c1406tlr (by decide +kernel) c1406tll_closed c1406tlr_closed
theorem c1406trl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406trl.values = true := by
  decide +kernel
theorem c1406trr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406trr.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1406trl c1406trr (by decide +kernel) c1406trl_closed c1406trr_closed
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 729543427
noncomputable def c1407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f31f0c4331fff3cfc3ff0031fcf3fc0f0f3f000003c00f300cfc
noncomputable def c1407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33f3bfcef3380f233383ce3cf7c3d0cf7ff1f3c4ff130f7f3d
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1407t⟩
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tl.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tr.values = true := by
  decide +kernel
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 732743427
noncomputable def c1408tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cc00003c00fc03fc0
noncomputable def c1408tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7f31f3c4031f3f0ffcfff3c31
noncomputable def c1408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1408tll c1408tlr
noncomputable def c1408trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e3038032f0f4f3dfcf40f2
noncomputable def c1408trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffce03cfcce3c3bf0e3338fce
noncomputable def c1408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1408trl c1408trr
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1408t⟩
theorem c1408tll_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tll.values = true := by
  decide +kernel
theorem c1408tlr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tlr.values = true := by
  decide +kernel
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1408tll c1408tlr (by decide +kernel) c1408tll_closed c1408tlr_closed
theorem c1408trl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408trl.values = true := by
  decide +kernel
theorem c1408trr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408trr.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1408trl c1408trr (by decide +kernel) c1408trl_closed c1408trr_closed
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 758343427
noncomputable def c1409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccfef3fbc3df0c4c3d03cbffc0ff0ffc33f0000f003c3cf3f0031
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1409t⟩
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  decide +kernel
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 761543427
noncomputable def c1410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3130f4cfc0003c00f0f0031
noncomputable def c1410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfef3fbffdf3f43fd3ff40f2
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1410t⟩
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tl.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tr.values = true := by
  decide +kernel
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 764743427
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313ff3ffc00c4cfc0003c00f0f3cfc
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfef0f40f20fcbcfe
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 3267151427
noncomputable def c1412tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30323c0f7f03dc00f70031000f7c03dfc3f030fccc3f0f03c00003f000fc0f00031
noncomputable def c1412tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33ff0cfc033ff3f30033fc0cff0fcc03f3c0fcf00f2fc0c800f2f03c8f3f3
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1412t⟩
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412tl.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412tr.values = true := by
  decide +kernel
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 8387151427
noncomputable def c1413tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff03cc03f03f000003c000c00cc0
noncomputable def c1413tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ffcfff0cfc0cf0f3cfcf3cfc
noncomputable def c1413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1413tll c1413tlr
noncomputable def c1413trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbf3203cbf3df0f433d3cf7c32
noncomputable def c1413trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf3fcbff20fcfccf
noncomputable def c1413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1413trl c1413trr
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1413t⟩
theorem c1413tll_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tll.values = true := by
  decide +kernel
theorem c1413tlr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tlr.values = true := by
  decide +kernel
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1413tll c1413tlr (by decide +kernel) c1413tll_closed c1413tlr_closed
theorem c1413trl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413trl.values = true := by
  decide +kernel
theorem c1413trr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413trr.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1413trl c1413trr (by decide +kernel) c1413trl_closed c1413trr_closed
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 9667151427
noncomputable def c1414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d0cc4c3dfff3cfc3ff0031fcf3fc0f0f3f000003c00f300cfc
noncomputable def c1414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333fff20fcfccff3c80f233cbc323cf7f3dfcc8ff2
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1414t⟩
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tl.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tr.values = true := by
  decide +kernel
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 16067151427
noncomputable def c1415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0c80f20fcc03130f7c3c0003c0033f3c3d
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1415t⟩
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  decide +kernel
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 21187151427
noncomputable def c1416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc3f333ffc3230f7c3d03cbffc0ff0ffc33f0000f003c3cf3f0031
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1416t⟩
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  decide +kernel
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 707175427
noncomputable def c1417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f300c4c3df0f40fc33f0c3c0003c00f0f3cfc
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1417t⟩
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  decide +kernel
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 707183427
noncomputable def c1418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ffc00c43f133f3cfc0003c00f0f0ffc
noncomputable def c1418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fff40f20fc83fd03f4cfdf3f4ffd
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1418t⟩
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tl.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tr.values = true := by
  decide +kernel
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 716791427
noncomputable def c1419tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fcfc3f3f03c0c3f330fc0c0f3303c00000f000fc000f03c
noncomputable def c1419tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f2f03cb0032003cb00f23c0f7f03dc00c4303dcc0f40032
noncomputable def c1419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1419tll c1419tlr
noncomputable def c1419trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cefc33bc0ce0c33b30ce0033b00cec0038c00ef0038c0ce
noncomputable def c1419trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcfc3f30cfcf33f300fcf03f3c03ccc0f3f03ccc3f3
noncomputable def c1419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c1419trl c1419trr
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1419t⟩
theorem c1419tll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tll.values = true := by
  decide +kernel
theorem c1419tlr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlr.values = true := by
  decide +kernel
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1419tll c1419tlr (by decide +kernel) c1419tll_closed c1419tlr_closed
theorem c1419trl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trl.values = true := by
  decide +kernel
theorem c1419trr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trr.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c1419trl c1419trr (by decide +kernel) c1419trl_closed c1419trr_closed
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 726391427
noncomputable def c1420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c33f3c3c0cf0f3cfc00cc00003c000c03cc0
noncomputable def c1420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0ce333bcce3cf7f3d30f7c3d0cf40f2
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1420t⟩
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tl.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tr.values = true := by
  decide +kernel
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 729591427
noncomputable def c1421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331fcf0cfc00c7cc00003c00fc03c3c
noncomputable def c1421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30338ccef33bf3df0f433d3cf40f2
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1421t⟩
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tl.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tr.values = true := by
  decide +kernel
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 732791427
noncomputable def c1422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d30f4cfc00c7c3d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c1422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccccefc380cef33bc0e0c3800e0cc80f23038f0e
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1422t⟩
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tl.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tr.values = true := by
  decide +kernel
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 742391427
noncomputable def c1423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe0fcc0fef0f40f233f8cfc00c4c3c0003c00f0f0c3d
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1423t⟩
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  decide +kernel
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 745591427
noncomputable def c1424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f83f303c80fe33f803130f7c3c0003c0033f3c3d
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1424t⟩
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  decide +kernel
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 758391427
noncomputable def c1425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffcfcf0cfcf3f03c0ff03f000003c00f303c3c
noncomputable def c1425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe0fcc0f203f8cfef0f4f3d00c433130f7f3d
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1425t⟩
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tl.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tr.values = true := by
  decide +kernel
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 761591427
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7ffc00c43f133f3cfc0003c00f0f0ffc
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcfcfe0ff8ffe0fc80fe3ff7ffd03c8cfe
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 764791427
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3ff3ffc00c4cfc0003c00f0f3cfc
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfe03c83f203fbcfe
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 8387199427
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf0cfcf0f033c3cf0cc0f3003000003c00fc00c3c
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c0f30fcc0cf3cf7f3d30f7c3d0cf40f2
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 9667199427
noncomputable def c1429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4f3cfcf0cfcf300c3c0003c00fc03c3c
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c3f3033cccffcf40f2f0f433d3cf40f3
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1429t⟩
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tl.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 21187199427
noncomputable def c1430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffcfcf0cfcf3f03c0ff03f000003c00f303c3c
noncomputable def c1430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc0f20fcc0fff0f4f3d00c433130f7f3d
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1430t⟩
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tl.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tr.values = true := by
  decide +kernel
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 22467199427
noncomputable def c1431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7ffc00c43f133f3cfc0003c00f0f0ffc
noncomputable def c1431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fc83f33ff7ffd03c80ff
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1431t⟩
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tl.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tr.values = true := by
  decide +kernel
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 710255447
noncomputable def c1432tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fcf00f030fccc3f3003c00003c000000f0c03c
noncomputable def c1432tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2fc0c4f00dfc0373031000c700310c0c4f031
noncomputable def c1432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c1432tll c1432tlr
noncomputable def c1432trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cef033830cecc33b00ce303cbc0f200338c0ce
noncomputable def c1432trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfcfc3f300fcf03f330fcc33f3
noncomputable def c1432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c1432trl c1432trr
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1432t⟩
theorem c1432tll_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tll.values = true := by
  decide +kernel
theorem c1432tlr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tlr.values = true := by
  decide +kernel
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c1432tll c1432tlr (by decide +kernel) c1432tll_closed c1432tlr_closed
theorem c1432trl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trl.values = true := by
  decide +kernel
theorem c1432trr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trr.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c1432trl c1432trr (by decide +kernel) c1432trl_closed c1432trr_closed
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 716655447
noncomputable def c1433t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cc03f30c33800f23003b30ce3c03400313c0c7303c00003c0000c3f30032
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c1433t⟩
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433t.values = true := by
  decide +kernel
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 726255447
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03100cf030fc000c40f0000003c000f3003cf00
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc30ce00f38fc0d3f0c430f13c03400f2
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 729455447
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc403130c7c3103030c00003000cc00cfc
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0ce333bcce3c37f0dfcc7c0d0c340f2
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 732655447
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc4f0310f0f030fc0f3f3c0c0f3303cc0000003c000f0c00303c
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf300fcc030e0c3383cce3cc340c323ccc4f00d3f03400f2
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 742255447
noncomputable def c1437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f83f303fbc0d03c8cfe30c4cfc00c4c3c0003000f0f3c31
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1437t⟩
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  decide +kernel
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 745455447
noncomputable def c1438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe0fcc0fef0340f233f8c31f0c4cfc000300000c4c0d
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1438t⟩
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  decide +kernel
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 758255447
noncomputable def c1439tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c40031cc0c43cfc33cf030fc00ff03fc003f03cfc0f0f000000f000003c00cf00c03c
noncomputable def c1439tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f30f3f8cffe303f800f2033c830fe0c3340f0d3fc373ff13fcc733f13c0343ccd
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c1439t⟩
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439tl.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439tr.values = true := by
  decide +kernel
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 761455447
noncomputable def c1440tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb55d16c6ad000b45b1ab44cdd16c6ad2d570151ab4002c0546ad1d5745b1ab44cdc0546ad1d570000528b55c00014a0004804599c000000004013370000508001316c6671d570151ab4
noncomputable def c1440tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x99b62d8b99baad8b62e6aeaaa2d8b90266a8b62e66eaaa2d8b905aaa8b62e66ea800a8b9abaa002a2e4000362db2502660009c540002a2db250266002a2e416a800a8b9
noncomputable def c1440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1440tll c1440tlr
noncomputable def c1440trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa8b6364000362d8d9abaad8b5d14099b62d7459baad8b5d1416ab62d745abaaa8b5d14099aa2d7459baaa8b5d16aea800a74505aad8b62e66ea800a74505aa0029d1416aaa2d745
noncomputable def c1440trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8a74830000d89d20ed5745b16d64cdd16c5b59d5745b16d6002d16c5b59d5701516d6b55c0545b58004c5b16ce000116c4e0800481516ce4cdc0545b5800b01516d6
noncomputable def c1440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c1440trl c1440trr
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2949222947001) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8b620545b16aa2d001401140010000), (unpackWindows 10 3 5 0xb02d5abab3754099daae755c99b80048000), c1440t⟩
theorem c1440tll_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tll.values = true := by
  decide +kernel
theorem c1440tlr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tlr.values = true := by
  decide +kernel
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1440tll c1440tlr (by decide +kernel) c1440tll_closed c1440tlr_closed
theorem c1440trl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trl.values = true := by
  decide +kernel
theorem c1440trr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trr.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c1440trl c1440trr (by decide +kernel) c1440trl_closed c1440trr_closed
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2949222947001) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 1987063447
noncomputable def c1441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb0313037c0d33f3cfc00000fcc3f0031
noncomputable def c1441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfccff333cbcf20fcfff3
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1441t⟩
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tl.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tr.values = true := by
  decide +kernel
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 3267063447
noncomputable def c1442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbc0d03370cd00c70310000cfcf3f000d
noncomputable def c1442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfccff333cbcf20fcfff3
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1442t⟩
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tl.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tr.values = true := by
  decide +kernel
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 5827063447
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf2c037c0d03c8031c0c4cfc0000c00f3f000d
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f300cc3f33fcc0cf
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 9667063447
noncomputable def c1444tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2759963bac4aba658eeb12ce9963bac44d6658eeb12ce98005ac4000000004000048045a9caba60016b10004963bac4
noncomputable def c1444tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaba7b8eeb11d69ae3bac40013b8eeb11359ae3bac40012b8eeb12ae9ae3bac4b3a6b8eeb12759ae3bac4
noncomputable def c1444tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2021208079044) c1444tllll c1444tlllr
noncomputable def c1444tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aeb000071500000008a05357000058974ea0001c5675700002814d67b8eeb12759ee3bac475a7b8eeb11d670000281
noncomputable def c1444tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d7002c76c6aec00b1db1b3b002c76c6aeb000072d026a0009c540002e2cc250001b8b3096ceb000072d
noncomputable def c1444tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3086739310357) c1444tllrl c1444tllrr
noncomputable def c1444tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3086452243140) c1444tlll c1444tllr
noncomputable def c1444tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13570005b454d711dc76c675c4771db175b11dc76c6aec4771db175b002c76c400c0171db100311dc76c6cec4771db1
noncomputable def c1444tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d5cb8eed16757163bb45759c58eed15d67000bb45759c0016d15357000bb459d5c002ed15357163bb45
noncomputable def c1444tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2703413500741) c1444tlrll c1444tlrlr
noncomputable def c1444tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d3a962cc4d9d5c58b3135d67162cc4d026a58b3135d676e3bb45759cb8eed153576e3bb459d5db8eed15357162cc4d
noncomputable def c1444tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x74ebb8b3135d676e2cc4d026bb8b31353576e2cc4db4ea58b3136aeb162cc4db3ac58b31367576e2cc4d
noncomputable def c1444tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970664225869) c1444tlrrl c1444tlrrr
noncomputable def c1444tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2703461956421) c1444tlrl c1444tlrr
noncomputable def c1444tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704756383153) c1444tll c1444tlr
noncomputable def c1444trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ceb00b176dacea02c5db6d3a80b176dabac02c5db409a80b176db4ebb8b3136aeb6e2cc4db3adb8b3135d3a80b176d
noncomputable def c1444trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaceb1dc5db409ac77176d74eb1dc5db6aeb017176d74ea05c5db6b3a817176db4ea05c5db6ceb017176d
noncomputable def c1444trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41474791277) c1444trlll c1444trllr
noncomputable def c1444trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9a800b8bab4ea00162eaaeb00058bab3ac00162e9d3a80058baabad1dc5db6ceb477176d00000114e0ab3a80058ba
noncomputable def c1444trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb3ac58ee38ad3a963b8e2abac58ee389d3a963b8e29d5c58ee389d67163b8e2026a58ee38ab3a963b8e2
noncomputable def c1444trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329047255266) c1444trlrl c1444trlrr
noncomputable def c1444trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3108154840941) c1444trll c1444trlr
noncomputable def c1444trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aeb6e3b8e274ebb8ee38ab3aee3b8e2b4ebb8ee389d676e3b8e20001b8ee3893576e3b8e29d5db8ee38809aee3b8e2
noncomputable def c1444trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb3ad1dc66eed3ac7719bbabad1dc66edd3ac7719bb0000229d20c0004771483026b1dc66eeb3ac7719bb
noncomputable def c1444trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3086854895842) c1444trrll c1444trrlr
noncomputable def c1444trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb3a71dc595c004c771657aba71dc595dd6980b1657b3a602c595d35980b16579d6602c595c0048171657
noncomputable def c1444trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x759d1dc676d35747719db9d5d1dc676e75700b19db9d671dc595dd69c7716574d5c02c676dd6700b19db
noncomputable def c1444trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329769944663) c1444trrrl c1444trrrr
noncomputable def c1444trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2948898428503) c1444trrl c1444trrr
noncomputable def c1444tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48478434) c1444trl c1444trr
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970756500557) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1b8ed71d963b8ee205c4058800b008a00140010000), (unpackWindows 16 3 5 0xb3ad575ad3ad67574ea04d5d69ceb34d67674eae9bace9d5c9ab80048000), c1444t⟩
theorem c1444tllll_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tllll.values = true := by
  decide +kernel
theorem c1444tlllr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tlllr.values = true := by
  decide +kernel
theorem c1444tlll_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2021208079044) c1444tllll c1444tlllr (by decide +kernel) c1444tllll_closed c1444tlllr_closed
theorem c1444tllrl_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tllrl.values = true := by
  decide +kernel
theorem c1444tllrr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tllrr.values = true := by
  decide +kernel
theorem c1444tllr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3086739310357) c1444tllrl c1444tllrr (by decide +kernel) c1444tllrl_closed c1444tllrr_closed
theorem c1444tll_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3086452243140) c1444tlll c1444tllr (by decide +kernel) c1444tlll_closed c1444tllr_closed
theorem c1444tlrll_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tlrll.values = true := by
  decide +kernel
theorem c1444tlrlr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tlrlr.values = true := by
  decide +kernel
theorem c1444tlrl_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2703413500741) c1444tlrll c1444tlrlr (by decide +kernel) c1444tlrll_closed c1444tlrlr_closed
theorem c1444tlrrl_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tlrrl.values = true := by
  decide +kernel
theorem c1444tlrrr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tlrrr.values = true := by
  decide +kernel
theorem c1444tlrr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970664225869) c1444tlrrl c1444tlrrr (by decide +kernel) c1444tlrrl_closed c1444tlrrr_closed
theorem c1444tlr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2703461956421) c1444tlrl c1444tlrr (by decide +kernel) c1444tlrl_closed c1444tlrr_closed
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704756383153) c1444tll c1444tlr (by decide +kernel) c1444tll_closed c1444tlr_closed
theorem c1444trlll_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444trlll.values = true := by
  decide +kernel
theorem c1444trllr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444trllr.values = true := by
  decide +kernel
theorem c1444trll_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41474791277) c1444trlll c1444trllr (by decide +kernel) c1444trlll_closed c1444trllr_closed
theorem c1444trlrl_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444trlrl.values = true := by
  decide +kernel
theorem c1444trlrr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444trlrr.values = true := by
  decide +kernel
theorem c1444trlr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329047255266) c1444trlrl c1444trlrr (by decide +kernel) c1444trlrl_closed c1444trlrr_closed
theorem c1444trl_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3108154840941) c1444trll c1444trlr (by decide +kernel) c1444trll_closed c1444trlr_closed
theorem c1444trrll_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444trrll.values = true := by
  decide +kernel
theorem c1444trrlr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444trrlr.values = true := by
  decide +kernel
theorem c1444trrl_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3086854895842) c1444trrll c1444trrlr (by decide +kernel) c1444trrll_closed c1444trrlr_closed
theorem c1444trrrl_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444trrrl.values = true := by
  decide +kernel
theorem c1444trrrr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444trrrr.values = true := by
  decide +kernel
theorem c1444trrr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329769944663) c1444trrrl c1444trrrr (by decide +kernel) c1444trrrl_closed c1444trrrr_closed
theorem c1444trr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2948898428503) c1444trrl c1444trrr (by decide +kernel) c1444trrl_closed c1444trrr_closed
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48478434) c1444trl c1444trr (by decide +kernel) c1444trl_closed c1444trr_closed
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970756500557) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part083
