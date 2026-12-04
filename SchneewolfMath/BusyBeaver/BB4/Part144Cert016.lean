import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part144
noncomputable def c1377M : Machine 4 := unpackMachine4 24706388457
noncomputable def c1377tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a335adf5300ecd6b7d4c000179b1c50a8c8eb7d4c03b23adf530002800040c000b79990300005e6618000000000600a828000180000179b0600002de6c40c
noncomputable def c1377tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x119d0eb5edd76743ad7b7400756f3cb1467401d7b75d9d0075edd0150000e25405456f3c990000000ca040004cc32810001360ca0405456f3cb1
noncomputable def c1377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548578945) c1377tll c1377tlr
noncomputable def c1377trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a323ad6ebc0ec8eb5baf00003ade65c002d6f3623000a01d6ebca8cd6bd5ea03b35af57a8a8c8ebd5ea76755ad7b7400280715a203b23af57a800056f3303
noncomputable def c1377trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1195d6b5af776575ad6bddd958075af746563ad6bddd958eb5af701515ade79c00756b79e703b35ad6ebc00056f363b0156000eb1d1958075af7
noncomputable def c1377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 725000870831) c1377trl c1377trr
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1210466393821) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b5b8eb7ad6a3ad403ad6f3bcd979980018000), (unpackWindows 6 3 5 0xec9519001c02a00028000), c1377t⟩
theorem c1377tll_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377tll.values = true := by
  decide +kernel
theorem c1377tlr_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377tlr.values = true := by
  decide +kernel
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548578945) c1377tll c1377tlr (by decide +kernel) c1377tll_closed c1377tlr_closed
theorem c1377trl_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377trl.values = true := by
  decide +kernel
theorem c1377trr_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377trr.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 725000870831) c1377trl c1377trr (by decide +kernel) c1377trl_closed c1377trr_closed
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1210466393821) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 24770388457
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4c03103cc43ff0000c330300cfc0300c
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc33ff03ffc0fc303ff433f203fc8f0ff
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 24898388457
noncomputable def c1379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc40f13330fccc0c4ff03030f3000c0c3033c0f0c
noncomputable def c1379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcb3fd33c83f203f70fdcfc703dccf43fd
noncomputable def c1379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1379tll c1379tlr
noncomputable def c1379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c3cc0cf03c00cc030c0c0c3
noncomputable def c1379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffccfff3fc0ffc3f0cfccff
noncomputable def c1379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c1379trl c1379trr
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1379t⟩
theorem c1379tll_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tll.values = true := by
  decide +kernel
theorem c1379tlr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tlr.values = true := by
  decide +kernel
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1379tll c1379tlr (by decide +kernel) c1379tll_closed c1379tlr_closed
theorem c1379trl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379trl.values = true := by
  decide +kernel
theorem c1379trr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379trr.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c1379trl c1379trr (by decide +kernel) c1379trl_closed c1379trr_closed
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 25026388457
noncomputable def c1380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf2c3f73fdc0f40f1c3c40fdff33ccc3f30c0c00c0c303333031
noncomputable def c1380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ffc3f33fc3ff3fcc3f3cfccff20fcb3f2ffcbff3
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1380t⟩
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tl.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tr.values = true := by
  decide +kernel
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 25218388457
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80fdc3f43f2c0c40f100c0c3030330f1
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff0fcf3f33fcfcff
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 25346388457
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4c031003c40ff10c03033cc000c3303003fc03fcc
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf3ff03ffc3fff03fccf0ff33ff433f20ffc833ff
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 2) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 2) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 2) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 25410388457
noncomputable def c1383tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff400f103fc4c0fd0cf303fcc000c330300c030c031
noncomputable def c1383tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff3cffc0fff0fffcf0ff0cfc83ff203fcc33ff
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1383t⟩
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tl.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tr.values = true := by
  decide +kernel
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 25474388457
noncomputable def c1384t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffcf0ff03fc80ff30cffc00f1303f4300c000c33030300c433f2
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1384t⟩
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384t.values = true := by
  decide +kernel
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 25538388457
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80fdc3f43f2c0c40f100c0c3030330f1
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff0fcf3f33fcfcff
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 2708457
noncomputable def c1386tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf103f303fcc300c4300c000c3303003fc033cc
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc833f203fc80ffd303f403fd30ff4cffd
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1386t⟩
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tl.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 2868457
noncomputable def c1387t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff20cfc80ff203ff4c0fd30ff4cffd003c43fcc300c4300c000c330300cf300ff1
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1387t⟩
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387t.values = true := by
  decide +kernel
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 3855828457
noncomputable def c1388tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19b9ce0a92500003820000739ce080005ce738201500000a04000000328100000000600a828000180000a00010300540003795
noncomputable def c1388tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8006fa37042803e6f280081f37cd28524000143c10a000393e000037b6058002806f6a28524001f2a800066f9bc2
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99840898) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19be407cdf373e6e01bf373dce739ce001c0018000), (unpackWindows 6 3 5 0x10a4292002002a00028000), c1388t⟩
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tl.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tr.values = true := by
  decide +kernel
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99840898) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 16655828457
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc8c0fd0c0cb3032300c400f1000c330300c03300f1
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff000ff003f300fc0fcec0338c0ce0c33b0fce
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 95828457
noncomputable def c1390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c433cc0ff300ff0000c3303000fc0300c
noncomputable def c1390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c3ff203f38cffd03fc4c0fd30ff433f2
noncomputable def c1390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1390tl c1390tr
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1390t⟩
theorem c1390tl_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tl.values = true := by
  decide +kernel
theorem c1390tr_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tr.values = true := by
  decide +kernel
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1390tl c1390tr (by decide +kernel) c1390tl_closed c1390tr_closed
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 159828457
noncomputable def c1391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f1c0f40f1c3c43f13330fcc00c0c303033031
noncomputable def c1391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0c3cecf383030fcb3f2c3f73fd33c8ff2
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1391t⟩
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tl.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tr.values = true := by
  decide +kernel
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 223828457
noncomputable def c1392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c3c40fdc3f703100c0c3030300f1
noncomputable def c1392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c3ce0fcb3f23fcb3ce
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1392t⟩
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tl.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tr.values = true := by
  decide +kernel
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 415828457
noncomputable def c1393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c73ff00c0303c0ccf0c33f30000c33030030c333f0
noncomputable def c1393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf030cfc83ff203f38ccfd33cc400f1303f4cffd
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1393t⟩
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tl.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tr.values = true := by
  decide +kernel
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 479828457
noncomputable def c1394tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c33c0ff03030f3000c0c30f0c3f30
noncomputable def c1394tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc40f1c3c4c313f30031c0c7331
noncomputable def c1394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1394tll c1394tlr
noncomputable def c1394trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f20ff73fd03cb0fdc0f733d03f4cfd
noncomputable def c1394trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c3ce0fcb3f23fcb3ce
noncomputable def c1394tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1394trl c1394trr
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1394t⟩
theorem c1394tll_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tll.values = true := by
  decide +kernel
theorem c1394tlr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tlr.values = true := by
  decide +kernel
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1394tll c1394tlr (by decide +kernel) c1394tll_closed c1394tlr_closed
theorem c1394trl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394trl.values = true := by
  decide +kernel
theorem c1394trr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394trr.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1394trl c1394trr (by decide +kernel) c1394trl_closed c1394trr_closed
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 543828457
noncomputable def c1395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff703d03c70f1cfc733d
noncomputable def c1395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1395tll c1395tlr
noncomputable def c1395trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03b3f23fc800ec3c8cf2c0c8c3203c83f2
noncomputable def c1395trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300c303cc0c003c3383cecf3b003
noncomputable def c1395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1395trl c1395trr
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1395t⟩
theorem c1395tll_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tll.values = true := by
  decide +kernel
theorem c1395tlr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tlr.values = true := by
  decide +kernel
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1395tll c1395tlr (by decide +kernel) c1395tll_closed c1395tlr_closed
theorem c1395trl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395trl.values = true := by
  decide +kernel
theorem c1395trr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395trr.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1395trl c1395trr (by decide +kernel) c1395trl_closed c1395trr_closed
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 607828457
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c4300c0f030c031cfcc333f0000c33030cf0c33ff0
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c0fce0000c0c0333ff433f2003c4c0fd333f43ff2
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 735828457
noncomputable def c1397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103f4c0cc0c40f1f3c0ff000c0c3033c3ff0
noncomputable def c1397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccc3cecf383330fcb3f20ff73fd3ff4ff2
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1397t⟩
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  decide +kernel
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 863828457
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc33f20ffc80fce300c400f1000c330300c030c0fd
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 1055828457
noncomputable def c1399tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10f330c031003c4300c000c33030033c030cc
noncomputable def c1399tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc03ce03f383cf233cf4c0fd0c3c833f2
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1399t⟩
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tl.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tr.values = true := by
  decide +kernel
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 1119828457
noncomputable def c1400tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc031cf33333cccff303f0c000c330300c03330cc
noncomputable def c1400tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333f4c0fd033f4c03d033c4c3f133fc4cf3d
noncomputable def c1400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1400tll c1400tlr
noncomputable def c1400trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff200fc833f2ccfc83cf233ff430f2cc3cb3cf2
noncomputable def c1400trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccc0f330fccc0fcecffc803ce30f38cfce
noncomputable def c1400tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1400trl c1400trr
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1400t⟩
theorem c1400tll_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tll.values = true := by
  decide +kernel
theorem c1400tlr_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tlr.values = true := by
  decide +kernel
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1400tll c1400tlr (by decide +kernel) c1400tll_closed c1400tlr_closed
theorem c1400trl_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400trl.values = true := by
  decide +kernel
theorem c1400trr_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400trr.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1400trl c1400trr (by decide +kernel) c1400trl_closed c1400trr_closed
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 1183828457
noncomputable def c1401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf73f1c0f40f1c0c7331c3c4ccc3030f0c33c003030c0f303fc0fcc
noncomputable def c1401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc333cccc3ce033b0cecf3b3f233c83f203cb0fd0ff73fdc3c8ff2
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1401t⟩
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  decide +kernel
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 1247828457
noncomputable def c1402t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff303f380f33033cc00f1303f4300c000c33030300c433f2
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1402t⟩
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402t.values = true := by
  decide +kernel
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 16687828457
noncomputable def c1403t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03f0cffff0fe0cfc8f0fe03ff800f1303f4300c000c33030300c7f032
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c1403t⟩
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403t.values = true := by
  decide +kernel
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 127828457
noncomputable def c1404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40fdc0c40f1c3c70cc0f30c0c00c0c3003333cc
noncomputable def c1404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c3fecff83c30fcb3f20ff40f2c3c8ff2
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1404t⟩
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tl.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tr.values = true := by
  decide +kernel
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 191828457
noncomputable def c1405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3c40fdc3f703100c0c3030300f1
noncomputable def c1405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c3fe0fcb3f23fcb3fe
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1405t⟩
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tl.values = true := by
  decide +kernel
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tr.values = true := by
  decide +kernel
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 255828457
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c40fdc3f703100c0c3030300f1
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c3fe3fc80fec3fb3fe
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 447828457
noncomputable def c1407tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a331aaed300ecc6abb4c0000b9b1c50a8c8e2bb4c03b238aed30002800040c000ab9990300002e6618000000000600a8280001800000b9b0600002ae6c40c
noncomputable def c1407tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d9b0071aad466c38d6ab40544573c99015155cf26519b0071aad0001330ca040004d8328103b35aaed3005400002810000000ca040540003895
noncomputable def c1407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 725000829772) c1407tll c1407tlr
noncomputable def c1407trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x280715a22a3238d57680545573cb1001d55cf2c40000e2b996766d5ad6ab40544573cb1466d1ad6ab5d9b46b5aad466d5ad6ab40074573cb1
noncomputable def c1407trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d573623000155cd8ec05456ab9e6001d5aae798000457330303b35ad576805446ab9e62a331ad57680ecc6b55da2a335ad576800746ab9e6
noncomputable def c1407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63499883994) c1407trl c1407trr
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2034487220909) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x56b58d6a38d6ab9c57300e2b9b2b55c6ab1c56b9980018000), (unpackWindows 6 3 5 0xec9519001c02a00028000), c1407t⟩
theorem c1407tll_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407tll.values = true := by
  decide +kernel
theorem c1407tlr_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407tlr.values = true := by
  decide +kernel
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 725000829772) c1407tll c1407tlr (by decide +kernel) c1407tll_closed c1407tlr_closed
theorem c1407trl_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407trl.values = true := by
  decide +kernel
theorem c1407trr_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407trr.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63499883994) c1407trl c1407trr (by decide +kernel) c1407trl_closed c1407trr_closed
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2034487220909) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 511828457
noncomputable def c1408tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c3fc3ff03030cf000c0c303cc3cf0
noncomputable def c1408tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc40f1c3c73313f330310cc4f31
noncomputable def c1408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1408tll c1408tlr
noncomputable def c1408trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2cff4ffd03cb0fd0cf733d03f43fd
noncomputable def c1408trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c3fe0fcb3f23fcb3fe
noncomputable def c1408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1408trl c1408trr
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1408t⟩
theorem c1408tll_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tll.values = true := by
  decide +kernel
theorem c1408tlr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tlr.values = true := by
  decide +kernel
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1408tll c1408tlr (by decide +kernel) c1408tll_closed c1408tlr_closed
theorem c1408trl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408trl.values = true := by
  decide +kernel
theorem c1408trr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408trr.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1408trl c1408trr (by decide +kernel) c1408trl_closed c1408trr_closed
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 575828457
noncomputable def c1409tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1409tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff703d03c70f1cfc733d
noncomputable def c1409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1409tll c1409tlr
noncomputable def c1409trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfb3f23fc833ec3c8cf2ccc8f3203c83f2
noncomputable def c1409trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0c3c3f83fecffb0c3
noncomputable def c1409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1409trl c1409trr
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1409t⟩
theorem c1409tll_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tll.values = true := by
  decide +kernel
theorem c1409tlr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tlr.values = true := by
  decide +kernel
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1409tll c1409tlr (by decide +kernel) c1409tll_closed c1409tlr_closed
theorem c1409trl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409trl.values = true := by
  decide +kernel
theorem c1409trr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409trr.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1409trl c1409trr (by decide +kernel) c1409trl_closed c1409trr_closed
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 639828457
noncomputable def c1410tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3133cc4300c0f030c031cfcc333f0000c33030cf0c33ff0
noncomputable def c1410tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c00030300c0f030cfc83ff2303f4ccfd33ff40ffe
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1410t⟩
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410tl.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410tr.values = true := by
  decide +kernel
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 767828457
noncomputable def c1411t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff80ff30cfc8c3fd33ff43ff2003c43fcc300c4300c000c330300cf30c0fd
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1411t⟩
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411t.values = true := by
  decide +kernel
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 831828457
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffe03fcc33fd0fff433f2300c400f1000c330300c030c0fd
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 1087828457
noncomputable def c1413t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcc3ff203ff8cffd303f4c3fd0cfc800f10ff30c0310c0300030cc0c00ff00cf300ff1
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1413t⟩
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413t.values = true := by
  decide +kernel
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 1151828457
noncomputable def c1414t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff30ffc80ffe33ff4c0fd30ff433f2003c43fcc300c4300c000c330300cf300ff1
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1414t⟩
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414t.values = true := by
  decide +kernel
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 1215828457
noncomputable def c1415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcc3fecfc8ff2cffb0fdc3c40fdc0c403030c0c0c03c43f2
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1415t⟩
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  decide +kernel
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 1279828457
noncomputable def c1416t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3303f433f203ff8c031000c330300c03000f1
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1416t⟩
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416t.values = true := by
  decide +kernel
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 1347188457
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40fdc0c40f1c3c70cc0f30c0c00c0c3003333cc
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c3c3cf0cfc30fcb3f20ff40f2c3c8ff2
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 1411188457
noncomputable def c1418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40f1c3c403d03303cc00c0c303033031
noncomputable def c1418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c3c3cf0cfc30fcb3f2cff40f2c3c8ff2
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1418t⟩
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tl.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tr.values = true := by
  decide +kernel
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 1539188457
noncomputable def c1419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f70f1c0c40f100f40cc0f3000c00c0c303030031
noncomputable def c1419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf3f0c0cfc33cff20f0c3f203cb0f2cfcb3c3
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1419t⟩
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tl.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tr.values = true := by
  decide +kernel
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 1667188457
noncomputable def c1420tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2401c6cf0002d5fa50c2ab3a6c6c70002d5fa6a8000157e8600002800050c00000000600aa28000180000113a0600002c4e850c
noncomputable def c1420tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x154d89f2840003f432810154000e2540003f4d89501540000a0400000032812ab201d6cf0aa969b5b3c2ab3a6d6cf00001d03281
noncomputable def c1420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732560841532) c1420tll c1420tlr
noncomputable def c1420trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2401d5f6805536afce90001a6c4e0800280717aa54acfd36b5559b3f4dad5566cfd36b1552b0003ad5566c000eb540550eafce9
noncomputable def c1420trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x154dabe59c0550eafd4b0154dabf52c0550eaf9670000d89d00c0000e2f9172ab201d5f68aa969b57da2ab3a6d5f680000eafd4b
noncomputable def c1420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732560840666) c1420trl c1420trr
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80262216389) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xabf5a6d403ae9b100e2dabc757bf4d89d0d89c0018000), (unpackWindows 6 3 5 0xaac9552002402a80028000), c1420t⟩
theorem c1420tll_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tll.values = true := by
  decide +kernel
theorem c1420tlr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tlr.values = true := by
  decide +kernel
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732560841532) c1420tll c1420tlr (by decide +kernel) c1420tll_closed c1420tlr_closed
theorem c1420trl_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420trl.values = true := by
  decide +kernel
theorem c1420trr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420trr.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732560840666) c1420trl c1420trr (by decide +kernel) c1420trl_closed c1420trr_closed
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80262216389) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 1731188457
noncomputable def c1421tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3100f300fcc300c43ff0000c330300cfc0300c
noncomputable def c1421tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0cfc80ff203f0c0ffd003f4c0fd00ff403f2
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1421t⟩
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tl.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tr.values = true := by
  decide +kernel
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 1795188457
noncomputable def c1422tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f400f1003f4c0fd00f300fcc000c330300c030c031
noncomputable def c1422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf03fc80cc303f0c03f203ff4033203cc833f2
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1422t⟩
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tl.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tr.values = true := by
  decide +kernel
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 1859188457
noncomputable def c1423tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330ccc3fc0c0c3c300f033c033000c0c303cc03f0
noncomputable def c1423tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dccf73f100f703d03c70f13f33031ccc43f1
noncomputable def c1423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1423tll c1423tlr
noncomputable def c1423trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc03cfc8ff2000f0f233cb3fdc3f43fd03c83f2
noncomputable def c1423trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f0c3f30fcf0cfc3cc0cf030f0c00f
noncomputable def c1423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1423trl c1423trr
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1423t⟩
theorem c1423tll_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tll.values = true := by
  decide +kernel
theorem c1423tlr_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tlr.values = true := by
  decide +kernel
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1423tll c1423tlr (by decide +kernel) c1423tll_closed c1423tlr_closed
theorem c1423trl_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423trl.values = true := by
  decide +kernel
theorem c1423trr_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423trr.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1423trl c1423trr (by decide +kernel) c1423trl_closed c1423trr_closed
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 1987188457
noncomputable def c1424tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc3333ccc0f300cc00c0c3030330cc
noncomputable def c1424tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703d03f70f1ff3303103c403d
noncomputable def c1424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1424tll c1424tlr
noncomputable def c1424trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8cf2cff40f2c3cbcf2
noncomputable def c1424trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fff30fcf3f33fcc3cf
noncomputable def c1424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1424trl c1424trr
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1424t⟩
theorem c1424tll_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tll.values = true := by
  decide +kernel
theorem c1424tlr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tlr.values = true := by
  decide +kernel
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1424tll c1424tlr (by decide +kernel) c1424tll_closed c1424tlr_closed
theorem c1424trl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424trl.values = true := by
  decide +kernel
theorem c1424trr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424trr.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1424trl c1424trr (by decide +kernel) c1424trl_closed c1424trr_closed
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 2179188457
noncomputable def c1425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff40fdc3f70f1c0c40f100f73ccc3303cc303003030c300c0330031
noncomputable def c1425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33fff3333c3cfcfcfff20fcf3f2c3c83f23fc8ff3
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1425t⟩
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tl.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tr.values = true := by
  decide +kernel
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 2307188457
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc40fcc0ff30c0310c03003cc000c3303003fc033cc
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff303f3c33f203fc83ff203ff4cffd303f403fd30ff403f2
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 2371188457
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1003f43fcc300c400f100f3033cc000c330300c0300fcc
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c0ff20ffc80ff333ff403f200ff4c3fd03ff433f2
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 2435188457
noncomputable def c1428t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c0ff203fcc03f200ff40ffd0cfc800fd300c400f100f300030cc0c0300c03f30c0fd
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1428t⟩
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428t.values = true := by
  decide +kernel
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 2499188457
noncomputable def c1429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40f1c3c403d03303cc00c0c303033031
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f3f33fcc3cfcfc8ff203cb0f20fc83f3
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1429t⟩
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tl.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 2627188457
noncomputable def c1430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40fdc0c40f1c3c70cc0f30c0c00c0c3003333cc
noncomputable def c1430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c3c3cf0cfc30fcb3f20ff40f2c3c8ff2
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1430t⟩
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tl.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tr.values = true := by
  decide +kernel
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 2691188457
noncomputable def c1431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3c40fdc3f703100c0c3030300f1
noncomputable def c1431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cfc30f3c3c30fcb3f23fcb3c3
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1431t⟩
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tl.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tr.values = true := by
  decide +kernel
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 2819188457
noncomputable def c1432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd03c803d03f70fdc0c40f100c0c3030330f1
noncomputable def c1432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0f0f3c30fcb3f23fc8fc3
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1432t⟩
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tl.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tr.values = true := by
  decide +kernel
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 2947188457
noncomputable def c1433tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5400002812a375ae6dd00edd6b9b742a371ae6dd0a8d8e39b7403b638e6dd00edc6b9b74000b9eb1030002800040c000b9e9903000067a618000000000600a82800018000019eb060000067ac714
noncomputable def c1433tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1511cf76c4007473ddb12a255ad72b4a8946b5cad03a51ad72b40e956b5cad2a2438d72b4054573dd99002401c72b405400038950001d30ca04000758328101511cf76640e90e35cad
noncomputable def c1433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1433tll c1433tlr
noncomputable def c1433trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1d1ae7b2805456b9eca000038e7b29dbb56b5ae5000a01c568805446b9eca76ed1ad6b95dbb0e35ae546ed1ad6b95dbb0071ae5001d5cf76c51bb0071ae546ec38d6b951bb56b5ae5
noncomputable def c1433trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1515aae5bc00756ab96f01511aae5bc002d73d62300015cf58ec00746ab96f00011cf4c0ca8dd6b55da03b75ad5768a8dc6b55da2a3638d57680ed8e355da03b71ad57680000e2b917
noncomputable def c1433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969987274) c1433trl c1433trr
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22640057777) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x573d8e7b5ae635c8e39ad6b1ad471a8071cf599e980018000), (unpackWindows 6 3 5 0xed951b001c02a00028000), c1433t⟩
theorem c1433tll_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tll.values = true := by
  decide +kernel
theorem c1433tlr_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tlr.values = true := by
  decide +kernel
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1433tll c1433tlr (by decide +kernel) c1433tll_closed c1433tlr_closed
theorem c1433trl_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433trl.values = true := by
  decide +kernel
theorem c1433trr_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433trr.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969987274) c1433trl c1433trr (by decide +kernel) c1433trl_closed c1433trr_closed
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22640057777) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 3011188457
noncomputable def c1434t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf03fc80fc303ff4c0fd00ff433f203cc4300c300c433f0000c330300ffc000f1
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1434t⟩
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434t.values = true := by
  decide +kernel
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 3075188457
noncomputable def c1435t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf0330c0fc30cfc8033203cc80ff200ff400f1303f4300c000c33030300c40ffd
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1435t⟩
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435t.values = true := by
  decide +kernel
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 3139188457
noncomputable def c1436tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1436tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f703dccf40fdc3c43f10cc733103c73f1
noncomputable def c1436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1436tll c1436tlr
noncomputable def c1436trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0f003300c303cfc8ff2cff4cf20fc8003
noncomputable def c1436trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0c3f30f0f3c00f0f0f3c33f0f00f
noncomputable def c1436tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c1436trl c1436trr
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1436t⟩
theorem c1436tll_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tll.values = true := by
  decide +kernel
theorem c1436tlr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tlr.values = true := by
  decide +kernel
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1436tll c1436tlr (by decide +kernel) c1436tll_closed c1436tlr_closed
theorem c1436trl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436trl.values = true := by
  decide +kernel
theorem c1436trr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436trr.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c1436trl c1436trr (by decide +kernel) c1436trl_closed c1436trr_closed
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 3267188457
noncomputable def c1437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f43fdc0f40f1c3c40fdff33ccc3f30c0c00c0c303333031
noncomputable def c1437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cff3ffcf3cf0fccff2ffc83f233cbcf2cfcb3f3
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1437t⟩
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tl.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tr.values = true := by
  decide +kernel
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 3459188457
noncomputable def c1438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c83fd03f70fdcff40f1c3c4c0c00c0c30c0c703d
noncomputable def c1438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f3f33fcfff2cfc8ff20fcfff3
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1438t⟩
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tl.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tr.values = true := by
  decide +kernel
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 3587188457
noncomputable def c1439tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff10ff30c031003c4300c000c3303003fc033cc
noncomputable def c1439tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf03fc83ff203fcccffd00ff4c3fd03ff433f2
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1439t⟩
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439tl.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439tr.values = true := by
  decide +kernel
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 3651188457
noncomputable def c1440tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300c400f103fc433cc000c330300c0303fcc
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c3ff203fcc33f230ff40ffd33ff40ff2
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1440t⟩
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tl.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 3715188457
noncomputable def c1441t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc0fcf03ff433f203fc800f1303f4300c000c33030300c403fd
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1441t⟩
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441t.values = true := by
  decide +kernel
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 3779188457
noncomputable def c1442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703100c0c3030300f1
noncomputable def c1442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cff30f3c3f30fcb3f23fcb3f3
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1442t⟩
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tl.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tr.values = true := by
  decide +kernel
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 3862388457
noncomputable def c1443tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2acc37d33016b30df4cc0000037d3300ab30134cc05acc04d33000530df4cc059ae000e4f166b800092429ae000e4f2f22800018000000000600a628000180000a0000c300530134cc0
noncomputable def c1443tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x35e4000de54002a69959935e4000123400000032810000fa64a040530003795014c0000a04ab58df43645ad637d0d900028df43642ad604d0d916b58134364015637d0d90d790000281
noncomputable def c1443tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22952493924) c1443tll c1443tlr
noncomputable def c1443trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x29a000268d96680009a365acc01bef44053006fbd12acc01bef44002806f69a2acc0026f44ab5be995995ad6fa65664002be995992ad69a656656b5a6995990156fa656656b30009bd1
noncomputable def c1443trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xab30ded85f5acc37b617d6b3012d85f014c04b617cab3012d85f014c37b617ca6b806f6ca59ae01bdb28a6b80096ca29a001be8d9668006fa3659ae0025b280000ded817
noncomputable def c1443tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2147940918) c1443trl c1443trr
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22991705497) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6fa013400de00240018000), (unpackWindows 11 3 5 0xb35ca6b9af25ad655ac055ad662acc02980028000), c1443t⟩
theorem c1443tll_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tll.values = true := by
  decide +kernel
theorem c1443tlr_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tlr.values = true := by
  decide +kernel
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22952493924) c1443tll c1443tlr (by decide +kernel) c1443tll_closed c1443tlr_closed
theorem c1443trl_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443trl.values = true := by
  decide +kernel
theorem c1443trr_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443trr.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2147940918) c1443trl c1443trr (by decide +kernel) c1443trl_closed c1443trr_closed
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22991705497) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 3878388457
noncomputable def c1444t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0fcf003f830f20cfc803fe300f4c031003c4300c000c330300c330c0fd
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1444t⟩
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444t.values = true := by
  decide +kernel
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 3881588457
noncomputable def c1445t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c30fd0cfc803fe300c400f1000c330300c030c0fd
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1445t⟩
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445t.values = true := by
  decide +kernel
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 3884788457
noncomputable def c1446tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f700f1303f4c031000c330300c03000f1
noncomputable def c1446tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00f8003ec00fb33f2cc0cbf0320cfc8f3f2
noncomputable def c1446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1446tll c1446tlr
noncomputable def c1446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3fcfcf0ff3f0fcf3c33c0fcf33f3cc0cf0033f00cfc0ff830fecc3f803fe30ffbc0cf
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1446t⟩
theorem c1446tll_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tll.values = true := by
  decide +kernel
theorem c1446tlr_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tlr.values = true := by
  decide +kernel
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1446tll c1446tlr (by decide +kernel) c1446tll_closed c1446tlr_closed
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tr.values = true := by
  decide +kernel
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 3894388457
noncomputable def c1447tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43fcc300c4300c000c3303003fc033cc
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c03fe03ff833f2303f4c3fd33ff43ff2
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1447t⟩
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447tl.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 3897588457
noncomputable def c1448t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fe03f3c0ff1303f433f20cf30c031000c330300c03000f1
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1448t⟩
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 2) c1448t.values = true := by
  decide +kernel
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 5187188457
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f70f1c0c40f100f70cc0f30c0c00c0c3003333cc
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00fcf0cfc3033cff2000c3f203cb0f2cfc83c3
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 5251188457
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70f103f70fd00c703100c0c3030300f1
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c00f033c3cf0f0f3c3cfc8ff2000cfc3
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 5379188457
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80fdc3f43f2c0c40f100c0c3030330f1
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3cfc3000c3c3cf0c00f
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 5507188457
noncomputable def c1452t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf0000c000f0033c00f1303f4300c000c33030300c433f2
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1452t⟩
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452t.values = true := by
  decide +kernel
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 5571188457
noncomputable def c1453tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1003f40031300c40f310cfc03ff0000c03030cc0c0300c
noncomputable def c1453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c000f0033c03cf03fc8000303ff403f20cfc80fc3
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1453t⟩
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tl.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tr.values = true := by
  decide +kernel
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 5635188457
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f2303f4003200cc8c031000c330300c03000f1
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c0ccf00f3c030f0030c0cc30003c00cf
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 5699188457
noncomputable def c1455tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1455tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff703d03c70f1cfc733d
noncomputable def c1455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1455tll c1455tlr
noncomputable def c1455trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c303cc0cf03000f0030fcb3f23fc8c03
noncomputable def c1455trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcc3c0cf0f3f00fcf0cfc3003c30f
noncomputable def c1455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c1455trl c1455trr
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1455t⟩
theorem c1455tll_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tll.values = true := by
  decide +kernel
theorem c1455tlr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tlr.values = true := by
  decide +kernel
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1455tll c1455tlr (by decide +kernel) c1455tll_closed c1455tlr_closed
theorem c1455trl_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455trl.values = true := by
  decide +kernel
theorem c1455trr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455trr.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c1455trl c1455trr (by decide +kernel) c1455trl_closed c1455trr_closed
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 5827188457
noncomputable def c1456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cb3fd33c80fdc3c703dc3f70313f33fcc333003030c0c0cf3300f1
noncomputable def c1456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33c00f033c3cf3fcc3f3cfcfff2cfc8ff200cfff3
noncomputable def c1456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1456tl c1456tr
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1456t⟩
theorem c1456tl_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tl.values = true := by
  decide +kernel
theorem c1456tr_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tr.values = true := by
  decide +kernel
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1456tl c1456tr (by decide +kernel) c1456tl_closed c1456tr_closed
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 5955188457
noncomputable def c1457t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c000f0cfc800330033c00f1303f4300c000c33030300c43032
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1457t⟩
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457t.values = true := by
  decide +kernel
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 6019188457
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc333fc83f2cfcbff203f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033c00fc03cff30fcf3f3ffcf0cf
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 6147188457
noncomputable def c1459tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc4c031003c4300c000c33030003c030cc
noncomputable def c1459tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c00cf00f3c0033303f430f20cfc8000f
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1459t⟩
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tl.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tr.values = true := by
  decide +kernel
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 6211188457
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf000cc000f0033c00f1303f4300c000c33030300c433f2
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 2) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 6275188457
noncomputable def c1461t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c00cf00f3c0ff3000cc03f30003c33f2303f400f2300c40030cc0c0300c003c40ff2
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1461t⟩
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461t.values = true := by
  decide +kernel
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 6339188457
noncomputable def c1462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80fdc3f43f2c0c40f100c0c3030330f1
noncomputable def c1462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c00f033c3cf0fcf3f300cc0f3c3ccff3
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1462t⟩
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tl.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tr.values = true := by
  decide +kernel
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 7747188457
noncomputable def c1463tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf303f0ccc3333ccc0fcc33f30000c3303003cc0300c
noncomputable def c1463tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f4cff1300f4cf3d003c40cf103f333fcc300c4c3f1
noncomputable def c1463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c1463tll c1463tlr
noncomputable def c1463trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c830f2cc3c83cf230ff40ffd033f4ccfd00ff4cffd
noncomputable def c1463trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3c03cf30f3c0fcf0ffcb3ff20cfcb33f203fc80fc3
noncomputable def c1463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1463trl c1463trr
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1463t⟩
theorem c1463tll_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tll.values = true := by
  decide +kernel
theorem c1463tlr_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tlr.values = true := by
  decide +kernel
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c1463tll c1463tlr (by decide +kernel) c1463tll_closed c1463tlr_closed
theorem c1463trl_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463trl.values = true := by
  decide +kernel
theorem c1463trr_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463trr.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1463trl c1463trr (by decide +kernel) c1463trl_closed c1463trr_closed
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 7811188457
noncomputable def c1464tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf303f0ccc3333ccc0fcc33f30000c3303003cc0300c
noncomputable def c1464tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfd300f4cf3d303f4c3f1300c400f1033c4cff1
noncomputable def c1464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c1464tll c1464tlr
noncomputable def c1464trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2cc3c83cf2cf3c8cffd00ff4c3fd03ff430f2
noncomputable def c1464trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf00f3cc3cf03f3f3ff2ccfc80ff20ffc80fc3
noncomputable def c1464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1464trl c1464trr
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1464t⟩
theorem c1464tll_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tll.values = true := by
  decide +kernel
theorem c1464tlr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tlr.values = true := by
  decide +kernel
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c1464tll c1464tlr (by decide +kernel) c1464tll_closed c1464tlr_closed
theorem c1464trl_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464trl.values = true := by
  decide +kernel
theorem c1464trr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464trr.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1464trl c1464trr (by decide +kernel) c1464trl_closed c1464trr_closed
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 7939188457
noncomputable def c1465tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccc0c0303f0ccc3303f30000c3303003cc33f30
noncomputable def c1465tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cf4cff1300f40cf1cff30c031003c4c3f1
noncomputable def c1465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c1465tll c1465tlr
noncomputable def c1465trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2cc3c83cf2cf3c8cffd033f4ccfd30ff430f2
noncomputable def c1465trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc3cf03f3c0fc3ccfc83ff2cffc803cf
noncomputable def c1465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1465trl c1465trr
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1465t⟩
theorem c1465tll_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tll.values = true := by
  decide +kernel
theorem c1465tlr_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tlr.values = true := by
  decide +kernel
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c1465tll c1465tlr (by decide +kernel) c1465tll_closed c1465tlr_closed
theorem c1465trl_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465trl.values = true := by
  decide +kernel
theorem c1465trr_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465trr.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1465trl c1465trr (by decide +kernel) c1465trl_closed c1465trr_closed
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part144
