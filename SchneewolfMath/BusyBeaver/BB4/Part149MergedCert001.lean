import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part149
noncomputable def c1370M : Machine 4 := unpackMachine4 16252948637
noncomputable def c1370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30ffccfe0ff8ffe03c4cfd00c3c3030f0ffd
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1370t⟩
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  decide +kernel
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 17532948637
noncomputable def c1371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3fe3ff83f303c4cfd00c3c3030f0cfe
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1371t⟩
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  decide +kernel
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 21372948637
noncomputable def c1372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffc30f3c3c00c3c300fc0cfc
noncomputable def c1372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff0ff8ffe33f7cfd33fbffe
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1372t⟩
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  decide +kernel
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 22652948637
noncomputable def c1373tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27baadaf9ac2eea000e6b27ba80039ac2eeab6be6b0002800048c000000006000548000180acd20000603759800048c
noncomputable def c1373tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ef9281000a35df790002bd77de40000000ca0405d806badcacf6d7aead37598d6ddbcdd66f5b76f005db5ebadc
noncomputable def c1373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2971446721204) c1373tll c1373tlr
noncomputable def c1373trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27ba806b6ce000e01aef18003b5ebbc62eea01adb38000006b896dd66000d694002adaf5eddd66b6bd7b400035eb896
noncomputable def c1373trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b3dbd6d7d7017635b5f5eb3d8d6d7d70176f5b5f5c0000d77c9f9eead7adb380000d713830000f5c4e0c0003d77c9f
noncomputable def c1373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 806033995470) c1373trl c1373trr
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671102373) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3d771aeeb6bdeb68d6d6bd601ac0018000), (unpackWindows 7 3 5 0x159ec05dcf752eebbacc0028000), c1373t⟩
theorem c1373tll_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tll.values = true := by
  decide +kernel
theorem c1373tlr_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tlr.values = true := by
  decide +kernel
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2971446721204) c1373tll c1373tlr (by decide +kernel) c1373tll_closed c1373tlr_closed
theorem c1373trl_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373trl.values = true := by
  decide +kernel
theorem c1373trr_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373trr.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 806033995470) c1373trl c1373trr (by decide +kernel) c1373trl_closed c1373trr_closed
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671102373) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 25212948637
noncomputable def c1374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3fe3ff83f303c4cfd00c3c3030f0cfe
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1374t⟩
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  decide +kernel
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 2236948637
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff800f10c3f730fdcc0f0c0fc000c0f0300c0f3c0fc
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cffffcc33cf3cf3f3ff3f0ff80ff30ffccfff3
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 6076948637
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc33fffb3fe3ff8033f3f70f133f4c3c00c3c3003c43fe
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033fff3cfccff3003f0cf
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 11196948637
noncomputable def c1377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f0f3c03c7cf000c3c30fcc3ff0
noncomputable def c1377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c0f300f833e0ff83f3
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1377t⟩
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tl.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tr.values = true := by
  decide +kernel
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 12476948637
noncomputable def c1378tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f0f3c03c7cf000c3c30fcc3ff0
noncomputable def c1378tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330ccffe3ff7ffd0ffbffe
noncomputable def c1378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1378tll c1378tlr
noncomputable def c1378trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3fcfff3003fcf33ccff3333cc3f3
noncomputable def c1378trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf0c3cf0ffc3fccf
noncomputable def c1378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c1378trl c1378trr
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1378t⟩
theorem c1378tll_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tll.values = true := by
  decide +kernel
theorem c1378tlr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tlr.values = true := by
  decide +kernel
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1378tll c1378tlr (by decide +kernel) c1378tll_closed c1378tlr_closed
theorem c1378trl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378trl.values = true := by
  decide +kernel
theorem c1378trr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378trr.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c1378trl c1378trr (by decide +kernel) c1378trl_closed c1378trr_closed
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 15036948637
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f0ffcfff3c3c00c3c3030f0cfc
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3fffffef3f43fe3ff83f3
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 16316948637
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcffe33f83fe0fccffd33f7cfd03c4030f0c0c3cf0f7ffd
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 17596948637
noncomputable def c1381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ffbffe0fcccfdf0f8c3c00c3c3003c7cfe
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1381t⟩
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  decide +kernel
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 18876948637
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffbcfd0ff80f100c3c3030f0cfd
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 21436948637
noncomputable def c1383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffc30f3c3c00c3c300fc0cfc
noncomputable def c1383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccff0ffcfff3ffbffe33f7cfd0ff83f3
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1383t⟩
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tl.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tr.values = true := by
  decide +kernel
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 23996948637
noncomputable def c1384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0ff83f333fc0f100c3c3030f0cfd
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1384t⟩
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  decide +kernel
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 25276948637
noncomputable def c1385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff03c4cfd00c3c3030f03fe
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1385t⟩
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  decide +kernel
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 2364948637
noncomputable def c1386tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1377006bab4739c01aead2ee7006bab4bbaa000e6b00548d71b9c73aa000e6b137a80039acbd660001230002800048c75660001232b3480001800000000060005480001800000b89c600002ae2748c
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4ddc35b5d5ca9b8d6d757739c35b5d5d37a806b6ce000035c4e0eee70d6d75773aa01adb3af5980035a5000001ae25800280035a50000000ca0400044e32817566000d696eea806b6ce
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728936921796) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xd7100d6b89c0018000), (unpackWindows 12 3 5 0x2a6e9bd6eeab9d5bd66eacd3775dce739c02a40028000), c1386t⟩
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tl.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728936921796) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 4924948637
noncomputable def c1387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f133f7ffc0ff0ffc03c7c3c33f03f000c3c3030f3cfc
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf3fcfff30f3cffefff83fe03fb0fecff83f3
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1387t⟩
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tl.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 6204948637
noncomputable def c1388tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c8c900001f1c0001400002431f6d70000090c00014d4c72432325f000003000000000000c000149000003006d72400000c0000003531c300
noncomputable def c1388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x50000cd2551c8c0007261000000000c5010000131c31404525f00335b4c41c60000784a147180001e12825f6c00035cd107230001c984
noncomputable def c1388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1413259517724) c1388tll c1388tlr
noncomputable def c1388trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xcd4c70351c8c00cd3c9897db00334f5e7182800001c0c0000003353167d07001e18d85c51c0078636172324000335f5072300334f26
noncomputable def c1388trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c51c0cd3d48f51c5000cd70fc525f0cd3d06f7d070334f523c97d000335c3f51c600000283df41c0000d83771470000360dd071400335c3f
noncomputable def c1388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 289274637322767) c1388trl c1388trr
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 552878255164709) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0xcd4c00cd3531c00070000c0000), (unpackWindows 16 3 6 0x51c8d07231497dc51c7d07097db51c6107187db5d471441c5097d0723240149000140000), c1388t⟩
theorem c1388tll_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tll.values = true := by
  decide +kernel
theorem c1388tlr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tlr.values = true := by
  decide +kernel
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1413259517724) c1388tll c1388tlr (by decide +kernel) c1388tll_closed c1388tlr_closed
theorem c1388trl_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388trl.values = true := by
  decide +kernel
theorem c1388trr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388trr.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 289274637322767) c1388trl c1388trr (by decide +kernel) c1388trl_closed c1388trr_closed
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 552878255164709) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 8764948637
noncomputable def c1389tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4e6ed7c169379bb5f05a4015236cf670002b66748c000ad7d1230054f5b3d9c4e6e000123000035f4180000a000123337480001800000000060005480001800000d99c60379b800048c
noncomputable def c1389tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x548dafed00153d6bfb40a9d806dccc2a57d6bfb03375f5afec02a76feb7333374bfadcbc2a5636bfb013bcb5fdbb44ef2000eed2e9cb5fdbb4cdd201b72f33758dafec0
noncomputable def c1389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3203106094004) c1389tll c1389tlr
noncomputable def c1389trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4e6ed7f5ab779bb5fd6ad000ad7f5a9539b80036a5de6e000da94054b5fd6ad0000fa0ca0400000032810001338ca0539bf5af4f44e6e36bd3d379b8daf4f4de6fd6bd3d000280036a5
noncomputable def c1389trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3374f5af8672a77d6be19f3748daf8670001d6cce0c00075afa172a7636be19ee9cbfad7de4ef2feb5f7ae9c806d7de0000feb6658002bfad7a64ef201b5f780000db3383
noncomputable def c1389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 448918) c1389trl c1389trr
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22739355116) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd7f5afa75b31b67d6bc6d7bfad00dad99c0018000), (unpackWindows 9 3 5 0x153b4ef374e779ba737cdd202a40028000), c1389t⟩
theorem c1389tll_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tll.values = true := by
  decide +kernel
theorem c1389tlr_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tlr.values = true := by
  decide +kernel
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3203106094004) c1389tll c1389tlr (by decide +kernel) c1389tll_closed c1389tlr_closed
theorem c1389trl_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389trl.values = true := by
  decide +kernel
theorem c1389trr_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389trr.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 448918) c1389trl c1389trr (by decide +kernel) c1389trl_closed c1389trr_closed
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22739355116) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 11324948637
noncomputable def c1390tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xab89d230002800048cbd6600012300002e27180000000006000548000180acd200006000003a27180
noncomputable def c1390tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a6eb6bab1137ab5cdcb82a6e01aeb1137a8d6dcb8015235c6e70054b5d1b9c4dea000e6b137ae56dcb8
noncomputable def c1390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732066956) c1390tll c1390tlr
noncomputable def c1390trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb6ba258a9bb9b95d5000001ae25af5980035a50000000ca0400044e3281000a000d694a9badb95d5
noncomputable def c1390trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a6e35b5d5c002e56d727000ad735c9c0000d713834dea01adb38054b72b6de0152b6b9b7800035d1383
noncomputable def c1390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60483734) c1390trl c1390trr
noncomputable def c1390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728996965060) c1390tl c1390tr
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xe6e56dcb5d11ae2e6b96d735cdcada35b5b95806b744eb89c0018000), (unpackWindows 6 3 5 0xa9ba6f5bd6602a40028000), c1390t⟩
theorem c1390tll_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tll.values = true := by
  decide +kernel
theorem c1390tlr_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tlr.values = true := by
  decide +kernel
theorem c1390tl_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732066956) c1390tll c1390tlr (by decide +kernel) c1390tll_closed c1390tlr_closed
theorem c1390trl_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390trl.values = true := by
  decide +kernel
theorem c1390trr_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390trr.values = true := by
  decide +kernel
theorem c1390tr_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60483734) c1390trl c1390trr (by decide +kernel) c1390trl_closed c1390trr_closed
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728996965060) c1390tl c1390tr (by decide +kernel) c1390tl_closed c1390tr_closed
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 12604948637
noncomputable def c1391tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c0fc3ff030f00f000c3c30fcc3cf0
noncomputable def c1391tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc4ffcfcf0cfcf3f3ffc
noncomputable def c1391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1391tll c1391tlr
noncomputable def c1391trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0330cccffe3ff7ffd0ffbffe
noncomputable def c1391trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cf0f303fc0f0c3ff0f
noncomputable def c1391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1391trl c1391trr
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1391t⟩
theorem c1391tll_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tll.values = true := by
  decide +kernel
theorem c1391tlr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tlr.values = true := by
  decide +kernel
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1391tll c1391tlr (by decide +kernel) c1391tll_closed c1391tlr_closed
theorem c1391trl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391trl.values = true := by
  decide +kernel
theorem c1391trr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391trr.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1391trl c1391trr (by decide +kernel) c1391trl_closed c1391trr_closed
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 15164948637
noncomputable def c1392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cfc3ff3ffc30f3c3c00c3c300fc0cfc
noncomputable def c1392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffcffe33f7cfd0ffbffe
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1392t⟩
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tl.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tr.values = true := by
  decide +kernel
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 16444948637
noncomputable def c1393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7cfc3ff3ffc30f3c3c00c3c300fc0cfc
noncomputable def c1393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff0ff8ffef3f4ffdfff7ffe
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1393t⟩
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tl.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tr.values = true := by
  decide +kernel
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 17724948637
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7cfc3ff3ffc30f3c3c00c3c300fc0cfc
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff0ff8ffef3f4cfef3fbffe
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 19004948637
noncomputable def c1395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfd3ff3ffc03c7c3c33f03f000c3c3030f3cfc
noncomputable def c1395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f30ff8ffefffbc3f
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1395t⟩
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tl.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tr.values = true := by
  decide +kernel
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 21564948637
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffc30f3c3c00c3c300fc0cfc
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff0ff8ffe0fc4cfdf3f7ffe
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 22844948637
noncomputable def c1397tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaeee000eab139badafaac4e6e000eab00548d71c9c0152f5c7270bbb8003aacddea0001230002800048ccdea0001232f5480001800000000060005480001800000b89c600002ae2748c
noncomputable def c1397tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28d6ddcc000af5b7730a9c806bbc4cdeaf5b76f377abd6ddbc2a72d7aef12f5db5ebbb4cdea35b76f2f5d806bbb4aeeeb6beab005d806bbb40176d7aeed377a8d6ddbc
noncomputable def c1397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 806293797548) c1397tll c1397tlr
noncomputable def c1397trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b5eb6a64e6e01adb58000006b896cdeab6bd7b777aadaf5ed0000d7ae25b77a80035a50152b6bd79400280035a50001138ca040002db3281cdea000d694002adaf5ed
noncomputable def c1397trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5dbd6d7dfbd76f5b5f7ef5d8d6d7df2a7235b5f7c05d8d6d7df2a72f5b5f7c0000d713830000f5c4e0cbbbb5eb6d6aeee01adb5939bb5eb6d6aeeed7adb580003d6d997
noncomputable def c1397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 806246332118) c1397trl c1397trr
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1eb88d715b5ef5b46b6b5eb00d6b89c0018000), (unpackWindows 11 3 5 0x17aec05d9539aeee5ddd39beef5cdea02a40028000), c1397t⟩
theorem c1397tll_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tll.values = true := by
  decide +kernel
theorem c1397tlr_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tlr.values = true := by
  decide +kernel
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 806293797548) c1397tll c1397tlr (by decide +kernel) c1397tll_closed c1397tlr_closed
theorem c1397trl_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397trl.values = true := by
  decide +kernel
theorem c1397trr_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397trr.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 806246332118) c1397trl c1397trr (by decide +kernel) c1397trl_closed c1397trr_closed
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 24124948637
noncomputable def c1398tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15235c6e70054b5f1b9ccd660001230002ae2748c000af89d2300003e27180000a0001232b3480001800000000060005480001800000b89c602f59800048c
noncomputable def c1398tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xae6ad7b72f0a9b806bac44dea35b72f2b9a8d6dcbc4dead7b72f335cadafab4bd72f6bead335c806bab4ae6a000e6b2f5c806bab4bd72b6bead335cbdafab4
noncomputable def c1398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338553416108) c1398tll c1398tlr
noncomputable def c1398trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x152b6bdb78054bdaf6de0000f6be25937a806b6ceae6a01adb3af5980035a5cd66000d69400044e32812a6ef6beb100000003281000a000d694000006b896
noncomputable def c1398trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbd72d7b5f5f35cb5ed7d7bd7235b5f5f35c8d6d7d72a6ed7b5f5c00035f1383000ad7b5e9eb9abdaf6e6ae6ab6bdb9937abdaf6e6000035c4e0ca9b8d6d7d7
noncomputable def c1398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338601305830) c1398trl c1398trr
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728984386244) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd7c46b8bdaf5b5ed7b46b6806b7c4eb89c0018000), (unpackWindows 10 3 5 0x335cdeb92a6f5cd537ae6b3bd6602a40028000), c1398t⟩
theorem c1398tll_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398tll.values = true := by
  decide +kernel
theorem c1398tlr_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398tlr.values = true := by
  decide +kernel
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338553416108) c1398tll c1398tlr (by decide +kernel) c1398tll_closed c1398tlr_closed
theorem c1398trl_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398trl.values = true := by
  decide +kernel
theorem c1398trr_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398trr.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338601305830) c1398trl c1398trr (by decide +kernel) c1398trl_closed c1398trr_closed
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728984386244) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 25404948637
noncomputable def c1399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cfc3ff3ffc30f3c3c00c3c300fc0cfc
noncomputable def c1399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffcffe33f7cfd0ffbffe
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1399t⟩
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tl.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tr.values = true := by
  decide +kernel
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 2428948637
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ddc01aead005b806bac4739c01aead2eea80039ac2dea000e6b2ee7006bab4000a35c6e71d59800048cbd660001232b348000180000000006000548000180000a0001231cea80039ac
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb770d6d757016e35b5d5dce70d6d7572dea01adb380000d71383bb9c35b5d5c000006b89673aa01adb39d5980035a50000b89ca0400280035a5bd66000d696eea806b6ce
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ae201ac0018000), (unpackWindows 11 3 5 0x2dcb7addd573ab7acdd5996eebb9ce7380028000), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 4988948637
noncomputable def c1401tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2e6abbee6b0002ed71c9c2e6a000e6b279a80039ac000a0001233359800048c000000006000548000180acd200006000028d71c9c
noncomputable def c1401tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcd66000d69400000032810000b89ca0400280035a5acf37daeb733598d77cec017201aeb1005cdf6bac4acf201aeb73359ed77cec
noncomputable def c1401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2721582135724) c1401tll c1401tlr
noncomputable def c1401trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2e6b7dadb3a7975f6bbb62e6a01adb3a79a806b6ce2e5c01aeeda797006bbb6cd66bbed794000006b89600017dae258b975f6bbb6
noncomputable def c1401trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xacf3b5b5d5c05c8d6d757acf235b5d5c05ced6d757acf235df6ec05ced77dbb000035c4e0c0006d71383017235df6eeb3ced77dbb
noncomputable def c1401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2721632925390) c1401trl c1401trr
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 720352741) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2efbdaee35df6b88d71bed601ac0018000), (unpackWindows 7 3 5 0x159e405ccf352e6b9acc0028000), c1401t⟩
theorem c1401tll_closed : every (GhostNGram.checkLocal c1401M c1401S 2) c1401tll.values = true := by
  decide +kernel
theorem c1401tlr_closed : every (GhostNGram.checkLocal c1401M c1401S 2) c1401tlr.values = true := by
  decide +kernel
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 2) c1401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2721582135724) c1401tll c1401tlr (by decide +kernel) c1401tll_closed c1401tlr_closed
theorem c1401trl_closed : every (GhostNGram.checkLocal c1401M c1401S 2) c1401trl.values = true := by
  decide +kernel
theorem c1401trr_closed : every (GhostNGram.checkLocal c1401M c1401S 2) c1401trr.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 2) c1401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2721632925390) c1401trl c1401trr (by decide +kernel) c1401trl_closed c1401trr_closed
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 2) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 720352741) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 6268948637
noncomputable def c1402tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1433537471d6550000090c6967c0000747167dd000003000000000000c000149000003006552400000c0000050000090c
noncomputable def c1402tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x759540003349400003531c5010001400033495d41f0cd4dd847dd64000354d0015d0033594c41f7400cd653000000000c501
noncomputable def c1402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 96039763760436) c1402tll c1402tlr
noncomputable def c1402tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x41f74334f419dd41a0cd4e15b00574334f419c575000335a3f41a580000283dd41a0000d6377dd4000cd68fda58a000007037dd6400cd3d5906960033537e0000000cd4c58575035385f697dd40d4e17da5a59f0000cd7515d6400cd3d5800000cd4c703
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 288716291694377) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 6 0xcd4c00cd0000c0000), (unpackWindows 13 3 6 0x1a59f7507d07dd00575d41a7dd64575941a59d6557dd405750000140000), c1402t⟩
theorem c1402tll_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tll.values = true := by
  decide +kernel
theorem c1402tlr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tlr.values = true := by
  decide +kernel
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 96039763760436) c1402tll c1402tlr (by decide +kernel) c1402tll_closed c1402tlr_closed
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tr.values = true := by
  decide +kernel
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 288716291694377) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 8828948637
noncomputable def c1403tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x337ab5f05a4aa6e000ead00028db3c9c000bb6cf27137ab5f05a4000a000123137a800048c000000006000548000180bd52000060337a800048c
noncomputable def c1403tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5cbf6dbcc000ad7c1790055edafdc0bd57b6bf70005c806dbccbd52fdb6ef00558dafdc0aa6ed7eead0b9bb5fbab4bd5201b6ef2f558dafdc0
noncomputable def c1403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797655972532) c1403tll c1403tlr
noncomputable def c1403trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x137ab5fb6adcdead7edab537a80036a5cdea000da94002b5fb6ad0000000ca040003667281cdea36bd3b137aedaf4eccdebb6bd3b000280036a5
noncomputable def c1403trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f54edaf85f0173b6be17c0006db3383bd5236be17c05c8daf85faa6efdb5f58b9bbf6d7d60000fdb665aa9b806d7d62e6e01b5f580000db3383
noncomputable def c1403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 448918) c1403trl c1403trr
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338567750892) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x35fbdb6636cf6d78daf7eda01b40018000), (unpackWindows 8 3 5 0x1725cdea9be6f54deb7aa40028000), c1403t⟩
theorem c1403tll_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403tll.values = true := by
  decide +kernel
theorem c1403tlr_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403tlr.values = true := by
  decide +kernel
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797655972532) c1403tll c1403tlr (by decide +kernel) c1403tll_closed c1403tlr_closed
theorem c1403trl_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403trl.values = true := by
  decide +kernel
theorem c1403trr_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403trr.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 448918) c1403trl c1403trr (by decide +kernel) c1403trl_closed c1403trr_closed
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338567750892) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 12668948637
noncomputable def c1404tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1404tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f43f133f7ffc33f3cfc3ff00f1
noncomputable def c1404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1404tll c1404tlr
noncomputable def c1404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cf0ff03c30ffc3c00f0ccc3f3fffbffd0ff8ffe00ccc0f
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1404t⟩
theorem c1404tll_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tll.values = true := by
  decide +kernel
theorem c1404tlr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tlr.values = true := by
  decide +kernel
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1404tll c1404tlr (by decide +kernel) c1404tll_closed c1404tlr_closed
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tr.values = true := by
  decide +kernel
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 15228948637
noncomputable def c1405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f0ffcfff3c3c00c3c3030f0cfc
noncomputable def c1405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffcffe33f7cfd0ffbffe
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1405t⟩
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tl.values = true := by
  decide +kernel
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tr.values = true := by
  decide +kernel
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 16508948637
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff0ff8ffef3f4ffdfff7ffe
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 17788948637
noncomputable def c1407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c1407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff0ff8ffef3f4cfef3fbffe
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1407t⟩
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tl.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tr.values = true := by
  decide +kernel
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 19068948637
noncomputable def c1408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f30ff8ffefffbc3f
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1408t⟩
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tl.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 21628948637
noncomputable def c1409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffc30f3c3c00c3c300fc0cfc
noncomputable def c1409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff0ff8ffe0fc4cfdf3f7ffe
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1409t⟩
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tl.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tr.values = true := by
  decide +kernel
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 22908948637
noncomputable def c1410tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9e6a000e6b00028d71b9c000af5c6e70b7a80039ac000a0001232f59800048c000000006000548000180acd20000603359800048c
noncomputable def c1410tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5bb5ebac4bd66f5b72f3359bd6dcbc016e01aeb12f598d6dcbc9e6ab6be6b2b3c806bab4acf2d7aead33598d6dcbc
noncomputable def c1410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788845492652) c1410tll c1410tlr
noncomputable def c1410trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x35eb896bd66b6bd797359adaf5e5000001ae25b35980035a50000b89ca0400280035a5bd66000d694002adaf5dd
noncomputable def c1410trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b3cbd6d7d7016e35b5f5eb3c8d6d7d7016ef5b5f5c0000d713839e6a01adb38b7ab5eb6ce9e6ad7adb380003d71383
noncomputable def c1410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788798027470) c1410trl c1410trr
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3d711ae2b6bdeb68d6d6bd601ac0018000), (unpackWindows 8 3 5 0xacf202de79a96f5cd677acc0028000), c1410t⟩
theorem c1410tll_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410tll.values = true := by
  decide +kernel
theorem c1410tlr_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410tlr.values = true := by
  decide +kernel
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788845492652) c1410tll c1410tlr (by decide +kernel) c1410tll_closed c1410tlr_closed
theorem c1410trl_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410trl.values = true := by
  decide +kernel
theorem c1410trr_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410trr.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788798027470) c1410trl c1410trr (by decide +kernel) c1410trl_closed c1410trr_closed
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 25468948637
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f0ffcfff3c3c00c3c3030f0cfc
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffcffe33f7cfd0ffbffe
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 1213268637
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fd0f083fe03c40fd00c3c3030f0cfd
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 1213428637
noncomputable def c1413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f080fe0ff80f100c3c3030f0cfd
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1413t⟩
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  decide +kernel
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 1213908637
noncomputable def c1414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83f33ff40f133f43c230f3cf0ffc033000c3c30fcc0f3c
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1414t⟩
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  decide +kernel
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 1214068637
noncomputable def c1415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f333f43fd0f08c3c0cc4cf000c3c303fc00f1
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1415t⟩
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  decide +kernel
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 1214228637
noncomputable def c1416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30f083fe0008cfd3ff43023cf3ff030f3f3000c3c30f3c00f1
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1416t⟩
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  decide +kernel
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 1214388637
noncomputable def c1417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ff83330308cfd3ff43c23cf3ff030f3f3000c3c30f3c00f1
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1417t⟩
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  decide +kernel
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 1214868637
noncomputable def c1418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33ff43f20ff80f100c3c3030f0cfd
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1418t⟩
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  decide +kernel
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 1215828637
noncomputable def c1419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f20ff80f100c3c3030f0cfd
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1419t⟩
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  decide +kernel
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 1215988637
noncomputable def c1420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f20ff80f100c3c3030f0cfd
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1420t⟩
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  decide +kernel
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 1276948637
noncomputable def c1421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f333f43fe30f0030f0c00f1
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1421t⟩
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  decide +kernel
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part149
