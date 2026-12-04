import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part157
noncomputable def c1378M : Machine 4 := unpackMachine4 9539068817
noncomputable def c1378tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b80079b92de6000207400280eebb1000aecbaec400065cc28100000000600000000328100007730a04002800040d
noncomputable def c1378tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbce00000e08b79d6ae86501500000e08b7980ee865016f57666e40029dcc55d000b5731574b799eae865
noncomputable def c1378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24593144249) c1378tll c1378tlr
noncomputable def c1378trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28007723bce15ad6ae800000ee6170000ecb985ef3800f5aba01547abb2c805556aecb2bce0001eaeaf381eb5aba
noncomputable def c1378trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16f5ab993c05b80ee64f016e7ab993cb799eb5743000b5765cacb7980077432de603d5d0cb79d6b5743
noncomputable def c1378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 702388011) c1378trl c1378trr
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817991858) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x15764eecd6b53d6a03d5d9756ae3d5c03b80038000), (unpackWindows 4 3 5 0x16e5bcc0028000), c1378t⟩
theorem c1378tll_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tll.values = true := by
  decide +kernel
theorem c1378tlr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tlr.values = true := by
  decide +kernel
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24593144249) c1378tll c1378tlr (by decide +kernel) c1378tll_closed c1378tlr_closed
theorem c1378trl_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378trl.values = true := by
  decide +kernel
theorem c1378trr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378trr.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 702388011) c1378trl c1378trr (by decide +kernel) c1378trl_closed c1378trr_closed
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817991858) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 10819068817
noncomputable def c1379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f330cfc30c0f3f2000c0c3ccc8032c0c8c0d00c00f13c370f2
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1379t⟩
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  decide +kernel
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 14671868817
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f000c00e0338cc30f34c0d0334cf000c0c3003c7032
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 14684668817
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc83cdc0c833203c4c0d00c0cf03fc0f0d
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f030ccc33f0c003cfc80ce0f38303
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 14703868817
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f34c0d03370cd33c00f100c0c30f0c30f1
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfc03fc0fcc3f03f8c03c0c803ec0f8cc3
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 14716668817
noncomputable def c1383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c83cdc0cb33203c4c0d00c0cf03fc0f0d
noncomputable def c1383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330c3c33f0c003cfc80fe0ff8303
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1383t⟩
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tl.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tr.values = true := by
  decide +kernel
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 15939068817
noncomputable def c1384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f330fcc30cfcc0df034cf100c00f1f3c7032
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1384t⟩
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  decide +kernel
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 21065468817
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2b5ae5cda85ad6b9736a1000ae5cda840029dcb40d45aa0002074056b9736a10000e58ca05ad41dcb9d80000000ca040541dcb9d8000000006000001dcb1802b50772e760002800040d
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a2c03b975da8b00ee5d7000a001dc8dad400eeb2e000003b965d16a8007743015003bacb80540000382b5600000e08ad69dcb44d6a2c001eae40569dcb44d6b5a772d134ad400eeb2e
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724507327161) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1dc772c0038000), (unpackWindows 11 3 5 0xd458a8b22d56b5a56b4056b5a82b5002a00028000), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724507327161) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 21068668817
noncomputable def c1386tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334300d0f03400f1000c000f0033c003f1
noncomputable def c1386tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc8c332c3cc8cc32c00c8c032c30cb0332
noncomputable def c1386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1386tll c1386tlr
noncomputable def c1386trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cc30e33c38c00ec33cb03f2c3fc8cc0e
noncomputable def c1386trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccfc3030fc3cc33030c30c33330cc3c3
noncomputable def c1386tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c1386trl c1386trr
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1386t⟩
theorem c1386tll_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tll.values = true := by
  decide +kernel
theorem c1386tlr_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tlr.values = true := by
  decide +kernel
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1386tll c1386tlr (by decide +kernel) c1386tll_closed c1386tlr_closed
theorem c1386trl_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386trl.values = true := by
  decide +kernel
theorem c1386trr_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386trr.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c1386trl c1386trr (by decide +kernel) c1386trl_closed c1386trr_closed
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 21071868817
noncomputable def c1387tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30038cc0e330c83ccd300c8c3320f03403f10c0340cf0000c000f0003c430cd
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc033fc330f00c30c30c3cc3c0c0ccc030f00c3003c000cc003c300cc303
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1387t⟩
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tl.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 21078268817
noncomputable def c1388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f370323c340cd33340f10fc4f3000c0c3003c0c0d
noncomputable def c1388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc30cff0cecf38cc3c03830ec3cb3f2003b30e
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1388t⟩
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tl.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tr.values = true := by
  decide +kernel
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 21084668817
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c8f0d3334fcd03c43f100c00f00fc0c0d
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f03ff3ce330cfc3c03b30e3ccb0f2cfcb0ce
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 21087868817
noncomputable def c1390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3332c3c8ccd3f370320fc4c0d00c00f003c4f0d
noncomputable def c1390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccc33f0c03fcf38c03c03b30ec338f03
noncomputable def c1390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1390tl c1390tr
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390tl_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tl.values = true := by
  decide +kernel
theorem c1390tr_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tr.values = true := by
  decide +kernel
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1390tl c1390tr (by decide +kernel) c1390tl_closed c1390tr_closed
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 21110268817
noncomputable def c1391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34fcd3034f0d3334ff003c4cf000c00f00fc03f1
noncomputable def c1391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0c33f0ffb3fe330f33e03fb3f2cccb0f2c0fb0fe
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1391t⟩
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tl.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tr.values = true := by
  decide +kernel
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 21116668817
noncomputable def c1392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032ccc8f0d3334fcd03c43f100c00f00fc0c0d
noncomputable def c1392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f0fff3fe330cfc3c0fb33e33cb3f23fcb0fe
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1392t⟩
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tl.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tr.values = true := by
  decide +kernel
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 21119868817
noncomputable def c1393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323c34ccd3f343f100c00f003c4c0d
noncomputable def c1393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcff8cc33f0f33ec3cb3f2c0fb0fe
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1393t⟩
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tl.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tr.values = true := by
  decide +kernel
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 22339068817
noncomputable def c1394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc30cff0f2cfc8cc33c3703200c00f13037332
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1394t⟩
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  decide +kernel
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 23619068817
noncomputable def c1395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0f0cfc30c0f3f2000ccc303cb032ccc8c0d00c00f13c370f2
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1395t⟩
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  decide +kernel
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 732668897
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f13037c0c00c0c3030300f1
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf03300cb03200380f3
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 758268897
noncomputable def c1397tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c0c3003c0cf0
noncomputable def c1397tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034ff1ffc43f1f0300f1c3c73f1
noncomputable def c1397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1397tll c1397tlr
noncomputable def c1397trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8fcdff343cdc334ccdf3373cd
noncomputable def c1397trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03333cc3fec0f80fec3fb3fe
noncomputable def c1397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1397trl c1397trr
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1397t⟩
theorem c1397tll_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tll.values = true := by
  decide +kernel
theorem c1397tlr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tlr.values = true := by
  decide +kernel
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1397tll c1397tlr (by decide +kernel) c1397tll_closed c1397tlr_closed
theorem c1397trl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trl.values = true := by
  decide +kernel
theorem c1397trr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trr.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1397trl c1397trr (by decide +kernel) c1397trl_closed c1397trr_closed
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 707068937
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc0dc0cbc0c00c000c30300f1
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 726268977
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccf3c0c800e30380f13034c0c00c000cf030032
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 732668977
noncomputable def c1400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf333cf0320038c0e03c4c0d00c0c0cf030032
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1400t⟩
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  decide +kernel
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 758268977
noncomputable def c1401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c303f000c00f033c0ff0
noncomputable def c1401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34f0d33343f1f333fcc03c4c0d
noncomputable def c1401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1401tll c1401tlr
noncomputable def c1401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f803ec0fb0f2c0c8332cccb3f2
noncomputable def c1401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0f333cc3fe3cf80fec3fb3fe
noncomputable def c1401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1401trl c1401trr
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1401t⟩
theorem c1401tll_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tll.values = true := by
  decide +kernel
theorem c1401tlr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tlr.values = true := by
  decide +kernel
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1401tll c1401tlr (by decide +kernel) c1401tll_closed c1401tlr_closed
theorem c1401trl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401trl.values = true := by
  decide +kernel
theorem c1401trr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401trr.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1401trl c1401trr (by decide +kernel) c1401trl_closed c1401trr_closed
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 764668977
noncomputable def c1402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dc0cbfcc03c4c0d3333ccc00c3c0cfc30fcc
noncomputable def c1402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fccf3e03f8cf3cfc8c3e03cb0f20fc833e
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1402t⟩
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tl.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tr.values = true := by
  decide +kernel
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 758269097
noncomputable def c1403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034ccdf0f00f10fc43f03fc0cf000c3c30f3c3ff0
noncomputable def c1403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf30ffb3fef0cf03e03fbfcd0f34fcdc0cb0fe
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1403t⟩
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  decide +kernel
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 726269177
noncomputable def c1404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13037cfc3ff3ffc0cf3f3c00c0330f0f0cfc
noncomputable def c1404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fcc3ce3f38cf3c3cb3f2c0cb33203c8cce
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1404t⟩
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tl.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tr.values = true := by
  decide +kernel
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 732669177
noncomputable def c1405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d00cbffc03c4c0d3cf3f3c00c0c3cf0f3cfc
noncomputable def c1405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcccce3f380f3cfc830e0ccb332c3c80ce
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1405t⟩
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tl.values = true := by
  decide +kernel
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tr.values = true := by
  decide +kernel
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 758269177
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034ccd3ff00f10fc7c3c33f03f000c0cf03fc03fc
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30fcccfe0ffb3fec0f80fe3f370320fcb0fe
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 764669177
noncomputable def c1407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f30fc8cfe0ff80f13034cfc00c3c3c3ff3032
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1407t⟩
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  decide +kernel
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 8387069197
noncomputable def c1408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13037f3cf3f3ffcf0f033c00c033030f0f3c
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cff3033cccfcfc80f3c0cb332c3c8cf3
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1408t⟩
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tl.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 8527868817
noncomputable def c1409tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034f0df3c70f133c4c0dfcc33303cc3c3000c0c300cc00f1
noncomputable def c1409tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff20038cf23ccb0f2cfcb03230c8ccd03370cdf337332
noncomputable def c1409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1409tll c1409tlr
noncomputable def c1409trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf33300ccfceff3b0333338f0efc3830e303bc0ecc3bcce
noncomputable def c1409trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cfc03f30fc33f3f33fcfcf3c3cccf30fcfff3
noncomputable def c1409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1409trl c1409trr
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1409t⟩
theorem c1409tll_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tll.values = true := by
  decide +kernel
theorem c1409tlr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tlr.values = true := by
  decide +kernel
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1409tll c1409tlr (by decide +kernel) c1409tll_closed c1409tlr_closed
theorem c1409trl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409trl.values = true := by
  decide +kernel
theorem c1409trr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409trr.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1409trl c1409trr (by decide +kernel) c1409trl_closed c1409trr_closed
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 21327868817
noncomputable def c1410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13fc3ff003c43f000c00f0c3c33f0
noncomputable def c1410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f34c0dcfc4ff1ffc4ccd
noncomputable def c1410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1410tll c1410tlr
noncomputable def c1410trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf380cec33b00eff3703230cbc0e
noncomputable def c1410trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0ffc3ffcf300cf03333cc03f
noncomputable def c1410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1410trl c1410trr
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1410t⟩
theorem c1410tll_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tll.values = true := by
  decide +kernel
theorem c1410tlr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tlr.values = true := by
  decide +kernel
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1410tll c1410tlr (by decide +kernel) c1410tll_closed c1410tlr_closed
theorem c1410trl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410trl.values = true := by
  decide +kernel
theorem c1410trr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410trr.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1410trl c1410trr (by decide +kernel) c1410trl_closed c1410trr_closed
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 854268977
noncomputable def c1411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc00ef038c0d00c0c0c03c7032
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1411t⟩
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  decide +kernel
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 854269177
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcfcce33cff0ec3cbc0e033b0323034f0d3cf00300cc0c3c03c7332
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 860668817
noncomputable def c1413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccc0ef0380f300cb03200c00f1303400e
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1413t⟩
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  decide +kernel
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 886268977
noncomputable def c1414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30320f34fcd3c343f13034ccd3f30ff03330cf000c00f00fc00f1
noncomputable def c1414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3fff8cf30ffb0fef3fb3fefcf833eccfb03ec3cb3f2f0f80fe
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1414t⟩
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tl.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tr.values = true := by
  decide +kernel
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 886269177
noncomputable def c1415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c43f13034ff000c0cf00fc0cfc
noncomputable def c1415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c3f83fecffbc3e3f37032c0f80fe
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1415t⟩
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tl.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tr.values = true := by
  decide +kernel
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 892668817
noncomputable def c1416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30fcccfe0ff8ffec0c83f200c00f13037c3e
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1416t⟩
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  decide +kernel
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 8579068937
noncomputable def c1417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f03233cc0f100c000c3030c0d
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1417t⟩
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  decide +kernel
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 8579068997
noncomputable def c1418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3003cc0d00c0c0c03c7032
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1418t⟩
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  decide +kernel
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 8579069077
noncomputable def c1419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32c3cbc323c37032ccc8f3c03c4c3c00c03300cf0c0d
noncomputable def c1419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccffc3cccf0f3ccf33fccff2f3cb3f2ffcbc0f
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1419t⟩
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tl.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tr.values = true := by
  decide +kernel
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 8579069197
noncomputable def c1420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33ff0f033cff3c3c8cf3f03f0323034f0d3cf00300cc0c3c03c7332
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1420t⟩
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  decide +kernel
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 15030268817
noncomputable def c1421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccd03c43f130343f03fc0cf000c3c30f3c3ff0
noncomputable def c1421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f0fc3fecff8cf3c0f80fe3f37fcdc0cb0fe
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1421t⟩
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tl.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tr.values = true := by
  decide +kernel
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 21379068937
noncomputable def c1422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8c0d3c34fcc00c030c33300f1
noncomputable def c1422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fcff3c3cb3f233cfc3f
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1422t⟩
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tl.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tr.values = true := by
  decide +kernel
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 1027068837
noncomputable def c1423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc0dc0c83cc00c000c03300f1
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1423t⟩
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  decide +kernel
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 1039868857
noncomputable def c1424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc73cc3f330f000c00f00f33fcc
noncomputable def c1424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc00ec0380333337ccd30340cdc337032
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1424t⟩
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tl.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tr.values = true := by
  decide +kernel
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 8707068897
noncomputable def c1425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33cf0f2cfc8ff3c0c8c0d3c343cc00c033003c7332
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1425t⟩
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  decide +kernel
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 9987068897
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc7fcc00c03cc3f30331
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fcf3033f032f3c4c0df034cf3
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
noncomputable def c1427M : Machine 4 := unpackMachine4 16387068897
noncomputable def c1427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xffc0c8cf303c40300f30c0d
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1427t⟩
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  decide +kernel
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 18947068897
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c73cc03c4ccc00c00ccc3303cc
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03f30fccf3c0c8c33f0cc03f
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 1027068937
noncomputable def c1429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3cccb0f2cfc8c0d3c343cc00c033003c7032
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1429t⟩
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  decide +kernel
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 1039868957
noncomputable def c1430t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f3f003b0033fc334300d3c334c0323cfc400f10cfc403cc000c3c0f003cc7f3f1
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1430t⟩
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430t.values = true := by
  decide +kernel
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 1030268977
noncomputable def c1431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03400f103fc4300dc30330f0c000c003f0c003003cc
noncomputable def c1431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf33333830f3033cccf32300c8cc3203cc8c0ce
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c1431t⟩
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tl.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tr.values = true := by
  decide +kernel
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 1033468977
noncomputable def c1432tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800050d0000000ca040001d232818c5536cef800554db3be02c5536cef831154db3be0c45403cef80b1500f3be08c5403cef8000000f37140000000060000038e9180015403cef8158a00f3be0
noncomputable def c1432tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1588b6778a98c62d9de2a7118b6778a90162d9de2a55889e778a9000ad9de2a4b18b6778a98c6279de2a40589e778a92c6279de2a4aac1e6ea1d8ab0000287714c0000a1d000a79de2a71189e778a9
noncomputable def c1432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730764557) c1432tll c1432tlr
noncomputable def c1432trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1e6e38256280000e0a98a0000382c46336cd574b18cdb355d8c6336cd5740550000382562203cd57631880f355dc46203cd57405880f355d2ab079de3462ac1e778d12c6203cd574058cdb355d
noncomputable def c1432trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ab079b674e2ac1e6d9d38ab0001e74c00280079ab2ab0001e74f14c00079d38c5479b713958a0007c4e2c5479b713a3150007c4e562803cdae8b150007c4ec454001f1380004dc7483
noncomputable def c1432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22898572326) c1432trl c1432trr
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382634105397) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9b6603ccf371e6d71d3371c0038000), (unpackWindows 15 3 5 0x18a622ac15585628ac47118c6312c6202c7115462a2c5402a80028000), c1432t⟩
theorem c1432tll_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tll.values = true := by
  decide +kernel
theorem c1432tlr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tlr.values = true := by
  decide +kernel
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730764557) c1432tll c1432tlr (by decide +kernel) c1432tll_closed c1432tlr_closed
theorem c1432trl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trl.values = true := by
  decide +kernel
theorem c1432trr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trr.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22898572326) c1432trl c1432trr (by decide +kernel) c1432trl_closed c1432trr_closed
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382634105397) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 1036668977
noncomputable def c1433tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15ca00fbbf08c5403eefc331500fbbf0e65403eefc005500fbbf00000000060000038e9180000003cdc50b1500fbbf0
noncomputable def c1433tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xae3a54340001d23281000a00014379954dbbbf02c5536eefc23154dbbbf0cc5536eefc00000003281
noncomputable def c1433tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22898523120) c1433tlll c1433tllr
noncomputable def c1433tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb18b7778a957327dde2a4002b7778a90162ddde2a73189f778a901627dde2a4b189f778a98c627dde2a79989f778a9
noncomputable def c1433tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c6203ed5772ae1f77cd1016203ed574aae1f77cd1cc62ddde2a7998b7778a95732ddde2a62ae1f77cd1
noncomputable def c1433tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411816515753) c1433tlrl c1433tlrr
noncomputable def c1433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 704084137) c1433tll c1433tlr
noncomputable def c1433trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500003828c6336ed577318cdbb55de66336ed574058cdbb55dcc6203ed57799880fb55d573203ed574b18cdbb55d
noncomputable def c1433trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8ab803ce8d8aae1e6ea1e0155371f89b2ae0000a1ea7280000e080001e6e3828ab8000287b94e0000a1e
noncomputable def c1433trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497332974466) c1433trll c1433trlr
noncomputable def c1433trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcc5479b79b8b151e6de6e8c5479b79bb3150007e6e5728001f938b150007e6e8c54001f9bb9950007e6e
noncomputable def c1433trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcab879b774caae1e6ddd38ab879b774f2ae0007dd3000a001e6acaae0007dd38ab8001f74f94e0007dd3
noncomputable def c1433trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81556611) c1433trrl c1433trrr
noncomputable def c1433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497333970618) c1433trl c1433trr
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411759383901) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4dbb01f603ccf371e6d71d3371c0038000), (unpackWindows 18 3 5 0x394e655c8ab855715ccab94e66398c631896310163ccab315462a2c5402a80028000), c1433t⟩
theorem c1433tlll_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tlll.values = true := by
  decide +kernel
theorem c1433tllr_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tllr.values = true := by
  decide +kernel
theorem c1433tll_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22898523120) c1433tlll c1433tllr (by decide +kernel) c1433tlll_closed c1433tllr_closed
theorem c1433tlrl_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tlrl.values = true := by
  decide +kernel
theorem c1433tlrr_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tlrr.values = true := by
  decide +kernel
theorem c1433tlr_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411816515753) c1433tlrl c1433tlrr (by decide +kernel) c1433tlrl_closed c1433tlrr_closed
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 704084137) c1433tll c1433tlr (by decide +kernel) c1433tll_closed c1433tlr_closed
theorem c1433trll_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433trll.values = true := by
  decide +kernel
theorem c1433trlr_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433trlr.values = true := by
  decide +kernel
theorem c1433trl_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497332974466) c1433trll c1433trlr (by decide +kernel) c1433trll_closed c1433trlr_closed
theorem c1433trrl_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433trrl.values = true := by
  decide +kernel
theorem c1433trrr_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433trrr.values = true := by
  decide +kernel
theorem c1433trr_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81556611) c1433trrl c1433trrr (by decide +kernel) c1433trrl_closed c1433trrr_closed
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497333970618) c1433trl c1433trr (by decide +kernel) c1433trl_closed c1433trr_closed
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411759383901) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 1046268977
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c80cd3034f0d33343cc03c4f3000c0c300fc03f1
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3c33b3ce03cf00e0c3b3f2cccb0f2003b30e
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 1049468977
noncomputable def c1435tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4c31f0c4f313f33fcc00c03f00f30031
noncomputable def c1435tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf034f0dfc3400df3c43f1ffc4c0d
noncomputable def c1435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1435tll c1435tlr
noncomputable def c1435trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3b0f2cfcb00ec0c83323f37fcd00cb332
noncomputable def c1435trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3ce3c3bf0ec3380f3
noncomputable def c1435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1435trl c1435trr
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1435t⟩
theorem c1435tll_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tll.values = true := by
  decide +kernel
theorem c1435tlr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tlr.values = true := by
  decide +kernel
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1435tll c1435tlr (by decide +kernel) c1435tll_closed c1435tlr_closed
theorem c1435trl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435trl.values = true := by
  decide +kernel
theorem c1435trr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435trr.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1435trl c1435trr (by decide +kernel) c1435trl_closed c1435trr_closed
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 1055868977
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83323c34ccd3f340f10fc40cc00c03f00f30c0d
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccc333ccc0f3cc3b0cec3cb3f2c03b3ce
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 1062268977
noncomputable def c1437tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d6c80007d02aba79c287156680f37c0b59a001f53000000f381400000000602d668000180000103a4602d668000a1c
noncomputable def c1437tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x156b000fb6555ac000ecd6d6b0003b352aac79becd4002800050db5b2001dfa000000032810000748ca04002c0e950d
noncomputable def c1437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733531801552) c1437tll c1437tlr
noncomputable def c1437trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d6b0014cb6b5ac0001a380554e07ea655ac00532d8055000038255ac03bed96d6b00efb650155383ed940001e70382
noncomputable def c1437trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa001e6ac0554e14cf60001381d20caab1e706beb5ac03eb2dad6b00006beb5ac001daf956b00f36be
noncomputable def c1437tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1471832632502) c1437trl c1437trr
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3121099111269) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x799e7081d3381c0038000), (unpackWindows 6 3 5 0x2d6b2ad62aac02a80028000), c1437t⟩
theorem c1437tll_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437tll.values = true := by
  decide +kernel
theorem c1437tlr_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437tlr.values = true := by
  decide +kernel
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733531801552) c1437tll c1437tlr (by decide +kernel) c1437tll_closed c1437tlr_closed
theorem c1437trl_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437trl.values = true := by
  decide +kernel
theorem c1437trr_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437trr.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1471832632502) c1437trl c1437trr (by decide +kernel) c1437trl_closed c1437trr_closed
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3121099111269) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 1078268977
noncomputable def c1438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c8ccd3034f0d0f343cc03c43f000c0cf03fc03f1
noncomputable def c1438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30ffb3fe03cf33e03fb3f2cccb0f2c0fb0fe
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1438t⟩
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tl.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tr.values = true := by
  decide +kernel
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 1081468977
noncomputable def c1439tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f103c4cf1f3c4fcc00c03f00f33fcc
noncomputable def c1439tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0334ccdf334f0dffc4c0df037f0d
noncomputable def c1439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1439tll c1439tlr
noncomputable def c1439trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333e00fb03e0cfb0f2c0c8332cccb3f2
noncomputable def c1439trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3fcfb0fecff8cf3
noncomputable def c1439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1439trl c1439trr
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1439t⟩
theorem c1439tll_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tll.values = true := by
  decide +kernel
theorem c1439tlr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tlr.values = true := by
  decide +kernel
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1439tll c1439tlr (by decide +kernel) c1439tll_closed c1439tlr_closed
theorem c1439trl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439trl.values = true := by
  decide +kernel
theorem c1439trr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439trr.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1439trl c1439trr (by decide +kernel) c1439trl_closed c1439trr_closed
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 1087868977
noncomputable def c1440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8f0d3334fcd03c43f100c03f00f30c0d
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3fe03cccf3c0fb33ecccb0f2cfcb0fe
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1440t⟩
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tl.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 1033468997
noncomputable def c1441tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3923281a48a0000a05b4900002810000000ca04a5280002810000000060000045c9180000003c5c524528000281
noncomputable def c1441tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa001e2ac0551e2eb26000078b920c0550000382000b1725434aab00f16b9559a001e916cda000091e
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089933) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf13c5d17240038000), (unpackWindows 10 3 5 0xaab59b46d24ab340555245914a52940028000), c1441t⟩
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441tl.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441tr.values = true := by
  decide +kernel
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089933) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 1036668997
noncomputable def c1442tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x10243140627ca00785d883226801e1762000000000c5010001593e154a175ca00785d880000000000c000000650243000000001d94051f5ca00785d88
noncomputable def c1442tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x89f5c01e129d523221e175f695d75c01e129d5f5d700784a757d75c785d5ca627d71e175729000159409283400003e1552155d75c785d5ca4c89f1e175729
noncomputable def c1442tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21474839053) c1442tll c1442tlr
noncomputable def c1442trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4993e13158014a1d94222648c8801d968f852a200764f425ca8800006879f2a200001a1e0052800001c08a89a000007026a26800001c0a26a200001a1e
noncomputable def c1442trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x528764f862d72a20001e16b7ca88000785ae26a20001e16b01230764f8a1800001d9409035d72800078a19f5ca0001e28689f2800078a1800050001d92b
noncomputable def c1442tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 220563750642278) c1442trl c1442trr
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 220585233238645) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x64f8401e10076476501d93d94090001c0000), (unpackWindows 17 3 6 0x226a248c89f2a25ca88c89f3226a27d77d75d75d700048048c89f29f5ca5d728014a000140000), c1442t⟩
theorem c1442tll_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tll.values = true := by
  decide +kernel
theorem c1442tlr_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tlr.values = true := by
  decide +kernel
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21474839053) c1442tll c1442tlr (by decide +kernel) c1442tll_closed c1442tlr_closed
theorem c1442trl_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442trl.values = true := by
  decide +kernel
theorem c1442trr_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442trr.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 220563750642278) c1442trl c1442trr (by decide +kernel) c1442trl_closed c1442trr_closed
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 220585233238645) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 1046268997
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3334fcd3034f0d03343cc03c4f3000c0c3003c03f1
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3c33b3ce0ccf00e0c3b3f2cccb0f2003b30e
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 1049468997
noncomputable def c1444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf100fc4ff313f0c7fc31ffcc4f031fc0c403cc000c00cf00c0c43c31
noncomputable def c1444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc30f3f0038cf0ef3c3bfccd300cbf0cd0c03430cd0f334c00e
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c1444t⟩
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tl.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tr.values = true := by
  decide +kernel
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 1055868997
noncomputable def c1445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdc0c8c0d3c34ccd0f300f100c00f003303f1
noncomputable def c1445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccc330cccf33cc3b0cec3cb3f2c03b3ce
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1445t⟩
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tl.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tr.values = true := by
  decide +kernel
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 1065468997
noncomputable def c1446tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3923281a4ca0000a05b4980002810000000ca04a5280002810000000060000045c9180000003c5c526528000281
noncomputable def c1446tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa001e2ac0551e2eba6000078b920c0550000382000b1725434aab80f16b955da001e916eda000099e
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089933) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf13c5d17240038000), (unpackWindows 10 3 5 0xaabddb46d26abb40555265994a52940028000), c1446t⟩
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tl.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tr.values = true := by
  decide +kernel
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089933) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 1071868997
noncomputable def c1447tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccd300c8300d003c403f10c33403cc30f30c0cc000c00cf003330cfcc
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfcf3ff30c3cf30f3cf3cc333303ccf303330cf8cf3e00ccc3f33
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1447t⟩
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447tl.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 1078268997
noncomputable def c1448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f34f0d0fc4c0d3334ff00f30cf000c00f00fc00f1
noncomputable def c1448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30ffb3fe0ccf33e03fb3f2cccb0f2c0fb0fe
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1448t⟩
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tl.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tr.values = true := by
  decide +kernel
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 1087868997
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8f0d3334fcd03c43f100c00f00f30c0d
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff833333cf33ec3cb3f2c0fb0fe
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 1039869037
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f10ff33fc3ff3c3c33f00f000c3c30c3c3cfc
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3c0cb00e00ccc0d3334ff10fc73f1ffc7ccd
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 1071869037
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc3ff0cfcf3f03fcf0f00fc00c3c3030f30fc
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03e30cccf33337ccd03c70f13037032
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 1039869057
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffc03c70f10ff33fc00c00f0c3c0ffc
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf00e00cccf33337ccd3fc7ff13037032
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 1071869057
noncomputable def c1453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333cf0323034ccdc0fb3fc03c70fc00c00fc0ff30f1
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1453t⟩
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  decide +kernel
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 2307069097
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73fc3ff3ffc03f30fc00c3030c0f03fc
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3303cccfc0c8c33f3c4c0df034cf3
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 8707069097
noncomputable def c1455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f03233cc0f100c033c0ff0c0d
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1455t⟩
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  decide +kernel
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 16387069097
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffc0c8cf3f3cc0f13034ffc00c03fcfff3c0d
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 18947069097
noncomputable def c1457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff33cf032f0cfcf303c4ffcfff3cfc00c0cfc0ff0c0d
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1457t⟩
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  decide +kernel
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 21507069097
noncomputable def c1458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcffc0c8cf303c40300ff0c0d
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1458t⟩
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  decide +kernel
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 1030269177
noncomputable def c1459tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03433cdc3ff000f103fc403fcc0ff3003c000c00ff0c03f00ffc
noncomputable def c1459tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff333f3830f30cfcccff230338c3f2300c8c0f203fc8c3ce
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1459t⟩
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tl.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tr.values = true := by
  decide +kernel
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 1033469177
noncomputable def c1460tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000143596a00002810000000ca040001d23281294a0000a068528000281000000006000003ce9180000003c5e52d428000281
noncomputable def c1460tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x280078ab0155179f09958900f163e0001179d20c0001e2f3822ab078be4771260007b4501540000e0a4cb0000a1e
noncomputable def c1460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 734958861) c1460tl c1460tr
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x789e2f79d3179c0038000), (unpackWindows 11 3 5 0x55624cb32d4562589300555a85a14a52940028000), c1460t⟩
theorem c1460tl_closed : every (GhostNGram.checkLocal c1460M c1460S 2) c1460tl.values = true := by
  decide +kernel
theorem c1460tr_closed : every (GhostNGram.checkLocal c1460M c1460S 2) c1460tr.values = true := by
  decide +kernel
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 2) c1460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 734958861) c1460tl c1460tr (by decide +kernel) c1460tl_closed c1460tr_closed
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 1036669177
noncomputable def c1461tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x748ca04002800050da65403eefc394600fbbf00000000ca04b1500fbbf08c5403eefc000000f3794000000006000003ce9180015403eefc331500fbbf0
noncomputable def c1461tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb1880fb55d8c6203ed57794c9f778a957287ddf2c405880fb55d8c627dde2a73189f778a9000a7dde2a40589f778a92c627dde2a69989f778a9
noncomputable def c1461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 734958861) c1461tll c1461tlr
noncomputable def c1461trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaae1e6fa1e0155379f89a2ae0000a1ecab8000287a8ce0000a1e57280000e099ca0000382a66203ed57794c80fb55d01540000e080001e6f382
noncomputable def c1461trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32ae0007dd3a338001f74c00280079ab2ab8001f74e2ae0007dd3cc54001f9ba9950007e6ee518001f938b150007e6e8c54001f9b80004de7483
noncomputable def c1461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497333970494) c1461trl c1461trr
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3511271011677) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3ec0799e6f79d3379c0038000), (unpackWindows 19 3 5 0x146732ae455c2ab9ca655ca5331cc6318c4b1880b1e5194cab315462a2c5402a80028000), c1461t⟩
theorem c1461tll_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461tll.values = true := by
  decide +kernel
theorem c1461tlr_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461tlr.values = true := by
  decide +kernel
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 734958861) c1461tll c1461tlr (by decide +kernel) c1461tll_closed c1461tlr_closed
theorem c1461trl_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461trl.values = true := by
  decide +kernel
theorem c1461trr_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461trr.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497333970494) c1461trl c1461trr (by decide +kernel) c1461trl_closed c1461trr_closed
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3511271011677) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 1046269177
noncomputable def c1462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c80cd3034f0d33343fc03c4f3000c0c300fc03f1
noncomputable def c1462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff3c33b3ce33cf00e0c3b3f2c3c83f2003b30e
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1462t⟩
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tl.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tr.values = true := by
  decide +kernel
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 1049469177
noncomputable def c1463tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc7c310cc4f313ff3ffc00c03f00ff0c31
noncomputable def c1463tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3037c0d0c34ff133c7cf10fc7ff1
noncomputable def c1463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1463tll c1463tlr
noncomputable def c1463trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03b0f20fcb3f2ff370323337ccd3f340f2
noncomputable def c1463trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcffce0f3b3ce3f38cf3
noncomputable def c1463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1463trl c1463trr
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1463t⟩
theorem c1463tll_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tll.values = true := by
  decide +kernel
theorem c1463tlr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tlr.values = true := by
  decide +kernel
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1463tll c1463tlr (by decide +kernel) c1463tll_closed c1463tlr_closed
theorem c1463trl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463trl.values = true := by
  decide +kernel
theorem c1463trr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463trr.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1463trl c1463trr (by decide +kernel) c1463trl_closed c1463trr_closed
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 1055869177
noncomputable def c1464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cb3323c34ccd3f340f10fc40fc00c03f00ff0c0d
noncomputable def c1464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fccc333ccccf3cc3b0ce0fcb3f2c03b3ce
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1464t⟩
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tl.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tr.values = true := by
  decide +kernel
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 1062269177
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1ccff33ffc003c730fc000c00ff0cc0f003fc
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff330ff8cffe0c3cc0ff20cf343fcd300c8c0fe
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 1065469177
noncomputable def c1466tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001435b6a80002810000000ca040001d23281294a0000a06a528000281000000006000003ce9180000003c5e52d528000281
noncomputable def c1466tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x280078ab0155179f29959900f16be0001179d20c0001e2f3822ab278be4773268007b4501540000e0a4db0000a9e
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 734958861) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x789e2f79d3179c0038000), (unpackWindows 11 3 5 0x55664db36d5566599340555aa5a94a52940028000), c1466t⟩
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tl.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tr.values = true := by
  decide +kernel
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 734958861) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 1078269177
noncomputable def c1467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf343f13034ccd3fc03fc00c0cf00fc00f1
noncomputable def c1467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ffb3fe33cc0fec0c83f2c0fb0fe
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1467t⟩
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tl.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tr.values = true := by
  decide +kernel
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 1081469177
noncomputable def c1468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccdf034ccdffc43f13fc4c0d33c7ffc03c43fc00c03f03ff3cf1
noncomputable def c1468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cc3f3fffb3fe3ff8cf3c3fb03e03fb0323f37fcd0fc83fe
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1468t⟩
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tl.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tr.values = true := by
  decide +kernel
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 1087869177
noncomputable def c1469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcf0fe0fcb03ecff8fcd3034ccd03c40300fc03fc0fc7032
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1469t⟩
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  decide +kernel
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 1030269197
noncomputable def c1470tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc4300dc3ff303fc03ff000f1c03f3003c003f00ff0000c033f00ffc003fc
noncomputable def c1470tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcccff300fccc0f30c3ccc3f303f3803ce30f38c03203f343fcd30338cfce
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1470t⟩
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470tl.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470tr.values = true := by
  decide +kernel
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part157
