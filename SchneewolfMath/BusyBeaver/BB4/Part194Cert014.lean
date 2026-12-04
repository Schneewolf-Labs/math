import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c1371M : Machine 4 := unpackMachine4 16677199597
noncomputable def c1371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8ccdf337c32f0c40f100c3c30f0f3c0d
noncomputable def c1371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcf3ffcfccff30ffc3ff0f8cfef3f833f
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1371t⟩
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  decide +kernel
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 16686799217
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f0cffcfe0fc8cfe30fcccdf0c80f100c3c31f034cf2
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 16693199237
noncomputable def c1373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccdc3c7c3103c7c0d3f303cccf300cc00c000cc333fcc
noncomputable def c1373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cfcc3ff0ff33f33f8ff2ffc83f233cbcf2cfcbcfe
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1373t⟩
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tl.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tr.values = true := by
  decide +kernel
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 16693199297
noncomputable def c1374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c8c32f0c8ccdc3c7c0df337c313f33fcc0f3003003330cccf300f1
noncomputable def c1374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fff3f03ff33ff0fc33f3cfc03f33fbcfeffc83f2cfc8ff230f8c3f
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1374t⟩
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tl.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tr.values = true := by
  decide +kernel
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 16693199337
noncomputable def c1375tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc0c30f0cfc30c0c00c03300033c0c
noncomputable def c1375tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc340f1ff33c31fcc7cf1
noncomputable def c1375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1375tll c1375tlr
noncomputable def c1375trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f3c83f23fcbf323f37fcdf0c8cf2
noncomputable def c1375trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff3f8ffefffbc3f
noncomputable def c1375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1375trl c1375trr
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1375t⟩
theorem c1375tll_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tll.values = true := by
  decide +kernel
theorem c1375tlr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tlr.values = true := by
  decide +kernel
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1375tll c1375tlr (by decide +kernel) c1375tll_closed c1375tlr_closed
theorem c1375trl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375trl.values = true := by
  decide +kernel
theorem c1375trr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375trr.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1375trl c1375trr (by decide +kernel) c1375trl_closed c1375trr_closed
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 16693199377
noncomputable def c1376tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c31fcc43cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c1376tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37f0d3337ccd3fc7ff133c7cf10fc7c0d
noncomputable def c1376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1376tll c1376tlr
noncomputable def c1376trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf8ff2ffc833e33cbcf2f0c8332fcc83f2
noncomputable def c1376trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f3ffbffe33fbcfe0ff8c3f
noncomputable def c1376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1376trl c1376trr
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1376t⟩
theorem c1376tll_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tll.values = true := by
  decide +kernel
theorem c1376tlr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tlr.values = true := by
  decide +kernel
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1376tll c1376tlr (by decide +kernel) c1376tll_closed c1376tlr_closed
theorem c1376trl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376trl.values = true := by
  decide +kernel
theorem c1376trr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376trr.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1376trl c1376trr (by decide +kernel) c1376trl_closed c1376trr_closed
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 16693199397
noncomputable def c1377tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c830f23c3c8f0323c337f0cdfc0cbf00d003c4f00dfcf3000300cf30f3ccfc0c430cd
noncomputable def c1377tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcfc3f3f3fcfff33f0ccfcf33f03cfff03f0c0fcf03f3c3f833f23cfcbf3f2fc3f8033f
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1377t⟩
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377tl.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377tr.values = true := by
  decide +kernel
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 16693199437
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034ccdfff3c3103c7cfc0ff3c3c00c3c3033f0ffc
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f0fc8cfef0c8cf2f3cbcfe
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 16693199457
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc0d3337ccdfff3c3100c03fc3ff00f1
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcfef3c83f233f8c3f
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 16693199477
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcc3ff0fccfe33c83f2f3f8ccd03c7c0dfff00300ff0ffcf0c7c32
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 16693199497
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337c3103c7c0d0ff0ffc00c0cfcf3f3ffc
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3f0cfccff33fbcfe33c83f2f0f8c3f
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 16693199537
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdff34ccd0fc7c0df337ffcf0c43fc00c03f03ff00f1
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cffff233f83f233cbcf23fcbcfe
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 16693199577
noncomputable def c1383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff37c32f337c0d3334fcd03c7ffcf0c43fc00c03f03ff03f1
noncomputable def c1383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffffe30fc33f0ff8cfef3f8ff2f3c83f2ffc8ffe
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1383t⟩
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tl.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tr.values = true := by
  decide +kernel
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 16696399217
noncomputable def c1384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c830f23c3c8f0323cf37f3cdfc0cbf0cd0c334f0cd3c0340030fc0c400f1fc03433cd
noncomputable def c1384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcfc3f3f3fcfff33f0ccfcf33f03cfff03f0c0fcf03f3c3f833f23cfcbf3f2fc3f8033f
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1384t⟩
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384tl.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384tr.values = true := by
  decide +kernel
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 16702799217
noncomputable def c1385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffc3ff3f8c3f0cfc3f2f0c8cf2f034030f0c40f13334cfe
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1385t⟩
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  decide +kernel
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 17985999237
noncomputable def c1386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffcc3ffc8cc30cff3f2f3343f2c3c4030c0300f13334ff2
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1386t⟩
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  decide +kernel
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 17985999297
noncomputable def c1387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbccd0fcb0f100c300c03c4ccd
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffcc3ffc8003330c33f
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1387t⟩
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tl.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 17985999337
noncomputable def c1388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccc03330cc3300f000c0c303cc03f0
noncomputable def c1388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0c0ccc33f0cfcd0fc40cd33343f2
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1388t⟩
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tl.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tr.values = true := by
  decide +kernel
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 17985999537
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c0f30fccff03f000c00f033c0ff0
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc33f0c3f233343cd3f34303
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 17985999597
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33f0fc8cc303c4030c0f0ccd
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 18117199217
noncomputable def c1391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffcc3c038cc30cfcff20fcb3f2333403003c70f1f337ff2
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1391t⟩
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  decide +kernel
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 18133199217
noncomputable def c1392tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f300ccc333300fcc03c30000c03030cc0c33c30
noncomputable def c1392tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300dcf3c733f1cffc400f1cf0c73331cfcc730f1
noncomputable def c1392tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c1392tlll c1392tllr
noncomputable def c1392tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cdcfc3400cd30337330d0f0373c0d0cc343f0d
noncomputable def c1392tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330cb3fcd300cb3ccd03334cccd0f33733cd
noncomputable def c1392tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1392tlrl c1392tlrr
noncomputable def c1392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1392tll c1392tlr
noncomputable def c1392trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00e00fc8c3f233fc80cf233cc800f2303c8ccf2
noncomputable def c1392trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0333f383003cc00cccce30c38cf0e30338c3ce
noncomputable def c1392trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c1392trll c1392trlr
noncomputable def c1392trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc30c30f30c30f30c3f0300c0c3303ccc0f3f03
noncomputable def c1392trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cfc033f30cfc0c3fcff0c003f300fccc3f
noncomputable def c1392trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209859) c1392trrl c1392trrr
noncomputable def c1392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211971) c1392trl c1392trr
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1392t⟩
theorem c1392tlll_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tlll.values = true := by
  decide +kernel
theorem c1392tllr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tllr.values = true := by
  decide +kernel
theorem c1392tll_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c1392tlll c1392tllr (by decide +kernel) c1392tlll_closed c1392tllr_closed
theorem c1392tlrl_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tlrl.values = true := by
  decide +kernel
theorem c1392tlrr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tlrr.values = true := by
  decide +kernel
theorem c1392tlr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1392tlrl c1392tlrr (by decide +kernel) c1392tlrl_closed c1392tlrr_closed
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1392tll c1392tlr (by decide +kernel) c1392tll_closed c1392tlr_closed
theorem c1392trll_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392trll.values = true := by
  decide +kernel
theorem c1392trlr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392trlr.values = true := by
  decide +kernel
theorem c1392trl_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c1392trll c1392trlr (by decide +kernel) c1392trll_closed c1392trlr_closed
theorem c1392trrl_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392trrl.values = true := by
  decide +kernel
theorem c1392trrr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392trrr.values = true := by
  decide +kernel
theorem c1392trr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209859) c1392trrl c1392trrr (by decide +kernel) c1392trrl_closed c1392trrr_closed
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211971) c1392trl c1392trr (by decide +kernel) c1392trl_closed c1392trr_closed
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 18165199217
noncomputable def c1393t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc03e03c0c30c30c33403cd000c030f0003c403f2
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1393t⟩
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393t.values = true := by
  decide +kernel
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 18625999337
noncomputable def c1394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33343f233cfc0c00c000c30300f1
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1394t⟩
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  decide +kernel
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 18625999537
noncomputable def c1395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccf33fccfcd0fc4ccd0fcbffc0ff0ffc33f00300fc3c3cf3f00f1
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1395t⟩
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  decide +kernel
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 18789199217
noncomputable def c1396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f33cfcf30cffccd0fc80f100c3c303337c3e
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1396t⟩
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  decide +kernel
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 18945999437
noncomputable def c1397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c1397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf33337ccd0fcbcf3
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1397t⟩
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  decide +kernel
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 24385999437
noncomputable def c1398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c0fc0ff000f00f000c0c303cc0cf0
noncomputable def c1398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0fc8303030c3cd0fc40cd3334fcd
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1398t⟩
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tl.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tr.values = true := by
  decide +kernel
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 24517199217
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30cfc00e3f343f20c380f10fc40f000c03300fc0ccd
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 24549199217
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334c0d3c340cd33c0ff000c0c303cc00f1
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0c0c0c300fc03e3f340f20fc833e
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 25189199217
noncomputable def c1401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30cfcc3e3f343f23cfbff003c7f3000c3c30f3c0ccd
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1401t⟩
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  decide +kernel
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 1310815237
noncomputable def c1402tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10e4000372c8a1c0001030078800040c43620001031b140000180000000006010e400001803c500000601c87000040c
noncomputable def c1402tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1c8a2ef9bc83c6801aef21b1a006bbc80028bbe6f2228a006bbc86c50000dcb000a006bbc8722801aef210ea006bbc8
noncomputable def c1402tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036160874284) c1402tllll c1402tlllr
noncomputable def c1402tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b1a66f9bc88a299be6f210ea66f9bc83c699be6f2000a66f9bc843a8bbe6f20f1a2ef9bc86c68bbe6f21c8a66f9bc8
noncomputable def c1402tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10d8aef945c721cbbe51722872ef945c01e2bbe5171cd8806b45c8a1c01ad170078806b45c436201ad1722d8806b45c
noncomputable def c1402tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1960384574556) c1402tllrl c1402tllrr
noncomputable def c1402tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2373555559368) c1402tlll c1402tllr
noncomputable def c1402tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf140d7776473639be51722d8e6f945c439035ddd90078e6f945c8b62bbe5171c8766f945c8a1d9be51710d8e6f945c
noncomputable def c1402tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10d880035a1721c000d68628700035a101e2000d684000000328143917cddd90f145f377646c517cddd900038003895
noncomputable def c1402tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1860808701796) c1402tlrll c1402tlrlr
noncomputable def c1402tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22870d77cd13c5035df345b140d77cd1721c35df3440000d77cd18b62000d685c8680038ad8a1a000e2b50e40d77cd1
noncomputable def c1402tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x721d7cdf344f145f37cd16c517cdf3440005f37cd1436235df345cd88d77cd18b6235df3450e45f37cd1
noncomputable def c1402tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32360594641) c1402tlrrl c1402tlrrr
noncomputable def c1402tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1982261638561) c1402tlrl c1402tlrr
noncomputable def c1402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1982310880348) c1402tll c1402tlr
noncomputable def c1402trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf168d778e5721a35de3962868d778e5439a35de3962d8df37cd101e37cdf3450d8df37cd173637cdf3440038d778e5
noncomputable def c1402trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x66f93826c5b7cde39400000653820000bbe4e090e6df378e5000f7cde395c86df378e58a1b7cde394f16df378e5
noncomputable def c1402trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861479790821) c1402trlll c1402trllr
noncomputable def c1402trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10d8e6f96a2721d9be5a8a28766f96a201e39be5a89cd8aef96a28a1cbbe5a88078aef96a24362bbe5a8a2d8aef96a2
noncomputable def c1402trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf1466f96ba3c50bbe5ae9b142ef96ba43919be5ae9b14006b6ba8b639be5a890e4006b6ba3c5001adae90e42ef96ba
noncomputable def c1402trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1982369601186) c1402trlrl c1402trlrr
noncomputable def c1402trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1960433391266) c1402trll c1402trlr
noncomputable def c1402trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2286aef99466c5a01ae518003aef9946721abbe65190e6806b946000e01ae519c86806b9468a1a01ae518f16806b946
noncomputable def c1402trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd72a1f439b9be6518f16e6f99466c5b9be6519c86e6f99463c5abbe6519b16aef9946000f9be651a286e6f9946
noncomputable def c1402trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1161435257158) c1402trrll c1402trrlr
noncomputable def c1402trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22d88d72a3701e235ca8dd0d88d72a37736235ca8ddc870d72a37439035ca8dcf140d72a376c5035ca8de2870d72a37
noncomputable def c1402trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8b637cca8dd0d8df32a3773637cca8de2875f32a373c517cca8ddb145f32a37721d7cca8dc078df32a37
noncomputable def c1402trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1160814733879) c1402trrrl c1402trrrr
noncomputable def c1402trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99822111) c1402trrl c1402trrr
noncomputable def c1402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1860902557370) c1402trl c1402trr
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2372800838865) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19be577cdf371aee01ac0018000), (unpackWindows 16 3 5 0x8b62e6c50d880f18a1ce439b169e2d439b1435c86b6283c5087200038000), c1402t⟩
theorem c1402tllll_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tllll.values = true := by
  decide +kernel
theorem c1402tlllr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tlllr.values = true := by
  decide +kernel
theorem c1402tlll_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036160874284) c1402tllll c1402tlllr (by decide +kernel) c1402tllll_closed c1402tlllr_closed
theorem c1402tllrl_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tllrl.values = true := by
  decide +kernel
theorem c1402tllrr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tllrr.values = true := by
  decide +kernel
theorem c1402tllr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1960384574556) c1402tllrl c1402tllrr (by decide +kernel) c1402tllrl_closed c1402tllrr_closed
theorem c1402tll_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2373555559368) c1402tlll c1402tllr (by decide +kernel) c1402tlll_closed c1402tllr_closed
theorem c1402tlrll_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tlrll.values = true := by
  decide +kernel
theorem c1402tlrlr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tlrlr.values = true := by
  decide +kernel
theorem c1402tlrl_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1860808701796) c1402tlrll c1402tlrlr (by decide +kernel) c1402tlrll_closed c1402tlrlr_closed
theorem c1402tlrrl_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tlrrl.values = true := by
  decide +kernel
theorem c1402tlrrr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tlrrr.values = true := by
  decide +kernel
theorem c1402tlrr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32360594641) c1402tlrrl c1402tlrrr (by decide +kernel) c1402tlrrl_closed c1402tlrrr_closed
theorem c1402tlr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1982261638561) c1402tlrl c1402tlrr (by decide +kernel) c1402tlrl_closed c1402tlrr_closed
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1982310880348) c1402tll c1402tlr (by decide +kernel) c1402tll_closed c1402tlr_closed
theorem c1402trlll_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trlll.values = true := by
  decide +kernel
theorem c1402trllr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trllr.values = true := by
  decide +kernel
theorem c1402trll_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861479790821) c1402trlll c1402trllr (by decide +kernel) c1402trlll_closed c1402trllr_closed
theorem c1402trlrl_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trlrl.values = true := by
  decide +kernel
theorem c1402trlrr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trlrr.values = true := by
  decide +kernel
theorem c1402trlr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1982369601186) c1402trlrl c1402trlrr (by decide +kernel) c1402trlrl_closed c1402trlrr_closed
theorem c1402trl_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1960433391266) c1402trll c1402trlr (by decide +kernel) c1402trll_closed c1402trlr_closed
theorem c1402trrll_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trrll.values = true := by
  decide +kernel
theorem c1402trrlr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trrlr.values = true := by
  decide +kernel
theorem c1402trrl_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1161435257158) c1402trrll c1402trrlr (by decide +kernel) c1402trrll_closed c1402trrlr_closed
theorem c1402trrrl_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trrrl.values = true := by
  decide +kernel
theorem c1402trrrr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trrrr.values = true := by
  decide +kernel
theorem c1402trrr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1160814733879) c1402trrrl c1402trrrr (by decide +kernel) c1402trrrl_closed c1402trrrr_closed
theorem c1402trr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99822111) c1402trrl c1402trrr (by decide +kernel) c1402trrl_closed c1402trrr_closed
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1860902557370) c1402trl c1402trr (by decide +kernel) c1402trl_closed c1402trr_closed
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2372800838865) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 2590815237
noncomputable def c1403tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc333f00c3c333c00c000c30030f00c0f00c
noncomputable def c1403tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f7c3f10c3f403f1f03c4f0f1fc3c4c3f1
noncomputable def c1403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1403tll c1403tlr
noncomputable def c1403tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc3c3f0f3fc3ff3ce0cf38f3ce03c3cfff203fc83ff23cfc8f3fdfcff403f2fcfcbfff2
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1403t⟩
theorem c1403tll_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403tll.values = true := by
  decide +kernel
theorem c1403tlr_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403tlr.values = true := by
  decide +kernel
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1403tll c1403tlr (by decide +kernel) c1403tll_closed c1403tlr_closed
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403tr.values = true := by
  decide +kernel
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 3870815237
noncomputable def c1404t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0c3f403f20cf3800f1000c3c0303c030f0f1
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1404t⟩
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404t.values = true := by
  decide +kernel
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 7710815237
noncomputable def c1405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc33cff03c030fc0cf30c3cf30000c3c030030c3c3f0
noncomputable def c1405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f00fc833ce0ff3830fd3c3c4fcf13ffc43cfd
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1405t⟩
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tl.values = true := by
  decide +kernel
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tr.values = true := by
  decide +kernel
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 8990815237
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0c030c4f00cf0fc3cff03f030fc30f3cc0f030000c3c030f30c0ff30
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff380f0f003c803f20cf383c3d0c3f4fff13c3c4fcf10c0f43cfd
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 14110815237
noncomputable def c1407tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c4f0f10cf3333cc003c7000c3c03033f0000c3c030ccfc0c0cc
noncomputable def c1407tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cfccf3f0cf3b33ce03cfc03f2c0fcb0ffdcc3f40ffd33ff4c3f2
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1407t⟩
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407tl.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407tr.values = true := by
  decide +kernel
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 16670815237
noncomputable def c1408tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f7f0f10c3f4f0fdfc03000f1000c3c0303c030f0f1
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcfc0f3f0fcfcff3f0cf38f3ce0cfc8f3f2fcfcbf3ce
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1408t⟩
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408tl.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
