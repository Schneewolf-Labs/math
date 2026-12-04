import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1485M : Machine 4 := unpackMachine4 8136717217
noncomputable def c1485tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x51d76150000000ca0400051c328100017620a04002ea8eba8000000006000004a8e180000a8a3aea00550000281
noncomputable def c1485tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800050e2abaebea914002baf2a652a8a0000e080555f54eb901540453ae40555e54eb901540d53ae4aae801aa45
noncomputable def c1485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815564317) c1485tll c1485tlr
noncomputable def c1485trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3aec4032aba006a348aaebafa8d2514e000100caae80088d2000b2a39438002ea8e50e000aebb3288aaebaf28d2
noncomputable def c1485trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1557d51ddd5d8d1d7d6b01540d51ddd5d8d1d7d4b00017951c5d5d88000d230173475e4cd5d88000d6b
noncomputable def c1485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22818146071) c1485trl c1485trr
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 707323150) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1d7d001aa3af7d501aa5e540228ebcb5474a8e451cebb00040000), (unpackWindows 5 3 5 0x155d015455140028000), c1485t⟩
theorem c1485tll_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tll.values = true := by
  decide +kernel
theorem c1485tlr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tlr.values = true := by
  decide +kernel
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815564317) c1485tll c1485tlr (by decide +kernel) c1485tll_closed c1485tlr_closed
theorem c1485trl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485trl.values = true := by
  decide +kernel
theorem c1485trr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485trr.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22818146071) c1485trl c1485trr (by decide +kernel) c1485trl_closed c1485trr_closed
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 707323150) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 14536717217
noncomputable def c1486tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb28ca9940005a51d3d000a88ca9940550111d3d00011d59854aa28008a1d000119474f4000598828101540000a040000003281001f28ca34000000001802a9e0022340007a2328d0001fab4a3400004748281
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x17369465ac05c811196b017319465ac002a23ab2b00011951e5c0005a5479701731d5a4cc0004a3a403514e000100c0006acc403000a88eb288aa28000382000a0001438002eaccca2000b28eb2880550114797
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 783100517) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x947488ea3ab6ad2946488cad28c6510223ab300040000), (unpackWindows 4 3 5 0x15455140028000), c1486t⟩
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tl.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 783100517) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 20936717217
noncomputable def c1487tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbab425940555a12d3d000afac25940550112d3d00012d59854aa2800891d0155584b4f400059882810001278ca04000558828101540000a0400000001800001093c600002a24faa80000000ca0400049f5615
noncomputable def c1487tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5ccb56833000b096acac05cc9f583300016849e5c055011279700015849e5c002a25ab2b0000fab100c002eaccca2514e000100c002c24f50e000a0001438002a24f50e000afab32880006acc403
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529858) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1096912d4b5693eb684ab090112d5a0fac2127a24fd598fab00040000), (unpackWindows 4 3 5 0x15455140028000), c1487t⟩
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tl.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tr.values = true := by
  decide +kernel
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529858) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 456733537
noncomputable def c1488tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c1488tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc703103c70f1cff0ffc33f3cfc0ff3ffc
noncomputable def c1488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1488tll c1488tlr
noncomputable def c1488trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd30f7c3d3fc7ff1c0f40fd
noncomputable def c1488trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f338fceff38c0e3ff7ffd30c8cce
noncomputable def c1488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1488trl c1488trr
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1488t⟩
theorem c1488tll_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tll.values = true := by
  decide +kernel
theorem c1488tlr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tlr.values = true := by
  decide +kernel
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1488tll c1488tlr (by decide +kernel) c1488tll_closed c1488tlr_closed
theorem c1488trl_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488trl.values = true := by
  decide +kernel
theorem c1488trr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488trr.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1488trl c1488trr (by decide +kernel) c1488trl_closed c1488trr_closed
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 456773237
noncomputable def c1489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef00f0f130f4c32c33303100c000c03300f1
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1489t⟩
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  decide +kernel
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 456773257
noncomputable def c1490tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1490tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ff3303103c73cc3333ccc0f30fcc
noncomputable def c1490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1490tll c1490tlr
noncomputable def c1490trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d03f70fd00f703dcfc4ff1ffc4c3d
noncomputable def c1490trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f338fceff38c0e3ff7ffd30c8cce
noncomputable def c1490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1490trl c1490trr
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1490t⟩
theorem c1490tll_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tll.values = true := by
  decide +kernel
theorem c1490tlr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tlr.values = true := by
  decide +kernel
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1490tll c1490tlr (by decide +kernel) c1490tll_closed c1490tlr_closed
theorem c1490trl_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490trl.values = true := by
  decide +kernel
theorem c1490trr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490trr.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1490trl c1490trr (by decide +kernel) c1490trl_closed c1490trr_closed
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 456773277
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0330f4c32003b03103c70cc00c00cc00c70f1
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 456773337
noncomputable def c1492tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc033f0ccfc33330000c003300ccc003f0
noncomputable def c1492tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c4c0f1033c4c031cffc000cc3033000f1
noncomputable def c1492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1492tll c1492tlr
noncomputable def c1492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c00c33ce0ff38330e0c03b300eccc38cffd30ff40ffd033f4303dcc0f4c0fd333f73032
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c1492t⟩
theorem c1492tll_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tll.values = true := by
  decide +kernel
theorem c1492tlr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tlr.values = true := by
  decide +kernel
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1492tll c1492tlr (by decide +kernel) c1492tll_closed c1492tlr_closed
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tr.values = true := by
  decide +kernel
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 456773377
noncomputable def c1493tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff0cffc033f0ccfc00ff0033c03cf0000c030f0cc3c33cf0
noncomputable def c1493tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303d00cf40ff1300f4303d300c400f1303300ccc3333003f1
noncomputable def c1493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c1493tll c1493tlr
noncomputable def c1493trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3320ccc80ffd33ff73032333f403fd0ccf7333d303f4c3fd
noncomputable def c1493trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f30c30c33c30c3cc30cf383fce0c03830ce0f338f003
noncomputable def c1493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c1493trl c1493trr
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c1493t⟩
theorem c1493tll_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493tll.values = true := by
  decide +kernel
theorem c1493tlr_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493tlr.values = true := by
  decide +kernel
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c1493tll c1493tlr (by decide +kernel) c1493tll_closed c1493tlr_closed
theorem c1493trl_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493trl.values = true := by
  decide +kernel
theorem c1493trr_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493trr.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c1493trl c1493trr (by decide +kernel) c1493trl_closed c1493trr_closed
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 456773397
noncomputable def c1494tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x59e3281000158d5e5405500002810000000ca0400055e32810154044d850002c6b1aa80000000060000046af1800000cb3c600002b2d1aa8
noncomputable def c1494tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14538000403000a89b2cac002800050e000b1abd438002b2cf50e015568d62f40554d968bd00013659e54aa2800899d015558d62f4aa28000382
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94590869) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1365ad1ad6350226cb46358b2cf8d5e89b00040000), (unpackWindows 4 3 5 0x15455140028000), c1494t⟩
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494tl.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494tr.values = true := by
  decide +kernel
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94590869) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 456773437
noncomputable def c1495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc3ff0cfcf3f03fcf0f00fc00c3c3030f30fc
noncomputable def c1495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fcfd30c8c0e30f7c3dc0c40f1c3c4cfd
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1495t⟩
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tl.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tr.values = true := by
  decide +kernel
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 456773457
noncomputable def c1496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc3d30c8c0ec0c40f100c00fcc3f30f1
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1496t⟩
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  decide +kernel
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 456773477
noncomputable def c1497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc3d30c8c0ec0c40f100c00fcc3f30f1
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1497t⟩
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  decide +kernel
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 456773537
noncomputable def c1498tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fc3fc3ff003f03f000c0cf0f3c33f0
noncomputable def c1498tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ffcf3f03fccff3ffc
noncomputable def c1498tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1498tll c1498tlr
noncomputable def c1498trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fdf0f70fd0ff703dcfc4ff1ffc4c3d
noncomputable def c1498trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff38ccefff4c32303bcce
noncomputable def c1498tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1498trl c1498trr
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1498t⟩
theorem c1498tll_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tll.values = true := by
  decide +kernel
theorem c1498tlr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tlr.values = true := by
  decide +kernel
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1498tll c1498tlr (by decide +kernel) c1498tll_closed c1498tlr_closed
theorem c1498trl_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498trl.values = true := by
  decide +kernel
theorem c1498trr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498trr.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1498trl c1498trr (by decide +kernel) c1498trl_closed c1498trr_closed
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 456773557
noncomputable def c1499tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fc3fc3ff003f03f000c0cf0f3c33f0
noncomputable def c1499tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ffcf3f03fccff3ffc
noncomputable def c1499tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1499tll c1499tlr
noncomputable def c1499trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fdf0f70fd0ff703dcfc4ff1ffc4c3d
noncomputable def c1499trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff38ccefff4c32303bcce
noncomputable def c1499tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1499trl c1499trr
noncomputable def c1499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1499tl c1499tr
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1499t⟩
theorem c1499tll_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tll.values = true := by
  decide +kernel
theorem c1499tlr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tlr.values = true := by
  decide +kernel
theorem c1499tl_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1499tll c1499tlr (by decide +kernel) c1499tll_closed c1499tlr_closed
theorem c1499trl_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499trl.values = true := by
  decide +kernel
theorem c1499trr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499trr.values = true := by
  decide +kernel
theorem c1499tr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1499trl c1499trr (by decide +kernel) c1499trl_closed c1499trr_closed
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1499tl c1499tr (by decide +kernel) c1499tl_closed c1499tr_closed
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 456773597
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x59e3281000158d5e5405500002810000000ca0400055e32810154044da50002c6b1aa80000000060000046af1800000db3c600002b6d1aa8
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14538000403000a89b6cac002800050e000b1abd438002b6cf50e015568d62f40554db68bd000136d9e54aa2800899d015558d62f4aa28000382
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94590869) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x136dad1ad6350226db46358b6cf8d5e89b40040000), (unpackWindows 4 3 5 0x15455140028000), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94590869) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 456781217
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fdc0f4ff1ffc4c3d0fc4cf1f3c40f100c3031c3c73f1
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc03f33bc0e3338fce30c8ffdfff43fd33f7cfdcff4c0e
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 8264645237
noncomputable def c1502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc32303bc03c0c40f100c000cc0330f1
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1502t⟩
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  decide +kernel
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 8264645257
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03303f0f130c8c0e00c703100c000cc0300f1
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 8264645277
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f1303c7c0f1003c4c031f00c700f130030000cc0030c030000c30030f00c3c00c
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300fc003c300f3c00ff00e0c00c000fcc03b30320c03800323c3c7f0f1c00c8f00e
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 8264645297
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaada38cbd22ab78e32f48002800050e0155c653704aa28000382000aca4143805500002810000000ca0405501127140000000060000032901800155cc49db00005203281
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaada39895f2ab78e6257caa72398e4b0155cc718ecaa70008e4b2a9d8e6392d5bb811cc3356efcc730cc002a38ca2b0001c65205caa2800891f000b8e328ac055011c63b
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1396803896323) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x398e011cc7308e638ca3290c7188e300040000), (unpackWindows 5 3 5 0x155b015455140028000), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1396803896323) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 8264645377
noncomputable def c1506t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f300f3c00c300e0c00c000f0c0c800f1000c8c00c000c0000c300c73032
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c1506t⟩
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506t.values = true := by
  decide +kernel
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 8264645397
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800050e000aea41438000520328101552753304aa2800038201552649d900550000281000000006000003a9018001540449c500000003281
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ab2c93257d59b811263b566f26498ecaaca24c95f2a8a002247c002a24ea2b2ab2c93af4945380004030001275205c002b24ea2b
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733535857618) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24ea49920224ea41927224e649889300040000), (unpackWindows 5 3 5 0x1559015455140028000), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733535857618) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 8264645457
noncomputable def c1508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303fc32c3c4c32303bc31c0c4c3130f003000f303cf0f00f1
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1508t⟩
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  decide +kernel
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 8264645477
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc32303bc03c0c40f100c003cc0f30f1
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 8264645557
noncomputable def c1510tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f1f00c400f10c3c7c03c000c0003c300f0c031
noncomputable def c1510tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03cf0030c03cf00efc3c730320c03bf00e
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c1510t⟩
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tl.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tr.values = true := by
  decide +kernel
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 9544693217
noncomputable def c1511tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4000d003c4c0f1033c43330cccc33030000c0303000cc0c031
noncomputable def c1511tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f300f0cc3b330e3c00f30320c0380ccd00334c0cd33337300e
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1511t⟩
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tl.values = true := by
  decide +kernel
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tr.values = true := by
  decide +kernel
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 9544773217
noncomputable def c1512tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc4003d003c73ff0300c403f103fc033f0ccfc030f0000c000f0cc3c03ff0
noncomputable def c1512tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fcc03c3fce0c33833ce3c00ccffdcc0c8c3fd303f403fd03ff4300e
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1512t⟩
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tl.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tr.values = true := by
  decide +kernel
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 14664701217
noncomputable def c1513tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1540000a04059def8bc001678be2f00b59df17bc02d678bdef00059df17bc001660be2f00b59def7bc02d660bdef00059def7bc02d66005ef00000000018051660002e800598017bc001660bdef00059e2f7bc0
noncomputable def c1513tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2df17c4d000b8bdf13405ae2f7c4d000b7bdf13400282f7c4d016a0bdf13405adef7c4d000b7c32aa40005ef861500018be18540005f0c61500018630a040005f0c28101540be1854aa28017c4d
noncomputable def c1513tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1513tll c1513tlr
noncomputable def c1513trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x282f09bf015f7be20cc057e2f88332a8a002267c05ae2f87b2514e000100c05782f8833016b7be1ec805a82f87b2000b7be1ec8002df0c7b22a8a0000e08002800050e000a0be1ec8002e2f87b2
noncomputable def c1513trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb57df178632d5f8bde18c057df178632d5f7bde18cb5782f7863015f7bde18c057e2f78632d5e005e18c002df109bf015e005e18c002e2f09bf000b7bc26fc05adef09bf016b8bc26fc05782f7863
noncomputable def c1513tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24296491455) c1513trl c1513trr
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770672213) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x317c5ef805f17c5f17bdef705ee005ef860000), (unpackWindows 5 3 5 0xb5015455140028000), c1513t⟩
theorem c1513tll_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tll.values = true := by
  decide +kernel
theorem c1513tlr_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tlr.values = true := by
  decide +kernel
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1513tll c1513tlr (by decide +kernel) c1513tll_closed c1513tlr_closed
theorem c1513trl_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513trl.values = true := by
  decide +kernel
theorem c1513trr_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513trr.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24296491455) c1513trl c1513trr (by decide +kernel) c1513trl_closed c1513trr_closed
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770672213) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 14664709217
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f303830ecc3b0f1333703100c3c3003c4c32
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 14664781217
noncomputable def c1515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdffc73f13fc703df3c70f133c703100c3c3003c43f1
noncomputable def c1515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3fff3bcce3f3bc03f038c323038ffd0ff73fdfff4cce
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1515t⟩
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tl.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tr.values = true := by
  decide +kernel
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 21064645237
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330ff0f130c8c0ec33303100c000c03300f1
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 21064645277
noncomputable def c1517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f30c800e303b03103c70cc00c00cc00c70f1
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1517t⟩
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  decide +kernel
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 21064645477
noncomputable def c1518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc32303bc03c0c40f100c00fcc3f30f1
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1518t⟩
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  decide +kernel
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 21064645497
noncomputable def c1519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc32303bc03c0c40f100c00fcc3f30f1
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1519t⟩
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  decide +kernel
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 22344693217
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334c0f1033c4ccf1cccc0c031000c003300ccc000f1
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0ff330e3c00c303f0c03b300e03334cccdcc0c8330e
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 22344773217
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1003f73ff0300c400f1ccfc00ff0000c003f00cfc03ff0
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0fc3fce3c00c303fcc0c8300e30ff40ffd33ff433ce
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 23624693217
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f10003430f1cc3c4f0f1300c7c031000c0c030f00c000f1
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0ffc0ce3c00c303ffc03800cecc0c8300e3c038c0ce
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 712653537
noncomputable def c1523tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c3c3003c0cf0
noncomputable def c1523tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1cff303103c70fc00f303c03f03fc
noncomputable def c1523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1523tll c1523tlr
noncomputable def c1523trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3337ccd0f3700dcfc4ff1ffc70cd
noncomputable def c1523trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff38cceff34c32303bcce
noncomputable def c1523tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1523trl c1523trr
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1523t⟩
theorem c1523tll_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tll.values = true := by
  decide +kernel
theorem c1523tlr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tlr.values = true := by
  decide +kernel
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1523tll c1523tlr (by decide +kernel) c1523tll_closed c1523tlr_closed
theorem c1523trl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523trl.values = true := by
  decide +kernel
theorem c1523trr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523trr.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1523trl c1523trr (by decide +kernel) c1523trl_closed c1523trr_closed
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 21192677217
noncomputable def c1524tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3cf00fc33f003c30f000c0c30f0c0cf0
noncomputable def c1524tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3fc7ff1c0343f1c0c40f1c3c73f1
noncomputable def c1524tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1524tll c1524tlr
noncomputable def c1524trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf338c323038ccecf34fcd3337ccd0f37fcd
noncomputable def c1524trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03fff38033f0cf03f
noncomputable def c1524tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1524trl c1524trr
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1524t⟩
theorem c1524tll_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tll.values = true := by
  decide +kernel
theorem c1524tlr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tlr.values = true := by
  decide +kernel
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1524tll c1524tlr (by decide +kernel) c1524tll_closed c1524tlr_closed
theorem c1524trl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524trl.values = true := by
  decide +kernel
theorem c1524trr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524trr.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1524trl c1524trr (by decide +kernel) c1524trl_closed c1524trr_closed
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 712693237
noncomputable def c1525tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x3173c000a7cc1765b28a295283053c000a7cc1765b000295285cc5c00e07071765b000015285d96c028a54a0530500381c1c0000127d20c00014c29f490145d92400000c000000000003001472400000c0171c9000003005d96c00000c00531700381c1c
noncomputable def c1525tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1731028a7d5485cc40029f5520531028a7d5485cc5d27d27cc0000549f49f3014c5d27d27cc0531000a7d54814c5ca7d27cc0c5cf28a29f3000014a7d27cc0530f28a29f305cc3c028a7cc0c5cf00a29f305cc3ca28a7cc1731729f49f30
noncomputable def c1525tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91323900272432) c1525tlll c1525tllr
noncomputable def c1525tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x7d20c501005300000140400000000c5013177002955600c5dc0000d5803177000155600c5dc28a555805cc5ca5607191731701581c6414c5ca5607191731700381c6431730a7d24170531700381c6414c5c05607190c15c0000d580
noncomputable def c1525tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x531728a7d23d00530a29f48f4c5cc28a7d23d14c5c029f48f4c5cc28a2972914c14029f48f5731700a7d23d31730000a5ca4c5d90000e0253173000005ca4c1470000e0255cf300000283400007d27d2153171c00038094c5cc00a29729
noncomputable def c1525tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 92135638436365) c1525tlrl c1525tlrr
noncomputable def c1525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1426633035868) c1525tll c1525tlr
noncomputable def c1525trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xc5d90000e06d00531f49f4974c5cc7d27d25d5cf30028a295573cc00000a555cf30000a295573cc28a28a5500531f49f5d24014c28a7d74931730a29f5d24014c00a7d74900530a7d53d04c5cc29f54f4131730029f5d24c5cc7d27d749
noncomputable def c1525trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x500000c0e14c1400001c0973170000070230f30028a29f5731729554f7130f30000a29f4c3cc28a28a7d5cc5c05553dc5731700354f7114c5c05553dc4530500354f7131764029581b4c5d928a5606d14c5c00d53dc4531729554f71
noncomputable def c1525trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 217535798927469) c1525trll c1525trlr
noncomputable def c1525trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x531700028c7e14c3ca29f3159730f28a7cc5614c3c029f3158c5cf00a54c563173ca2953159730f00a7cc563173c00033159731728a2992a3053c0003315973170002992a0001527d2303973170000192a5cc5c028a64a8c5cf00054c56
noncomputable def c1525trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xc5d928a29b2b31764000a6cacc5d900a29b2b317640000240cc147000009033171c0000240cc5d900001b2b14c5d27d231f8531729f48c7e5cc5ca7d231f8531728a28c7e14c5c028a31f9731700a28c7e5cc5ca28a31f9731749f48c7e
noncomputable def c1525trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408017598319742) c1525trrl c1525trrr
noncomputable def c1525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22178728974) c1525trl c1525trr
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408018280239677) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x1f49f28a7c029f28a5402950005527d229f48a28a00a28000a0000c0000), (unpackWindows 14 3 6 0x31765731714c5cc5cf5cc3c530f3053cc5cc00530c5c73051c5305000140000), c1525t⟩
theorem c1525tlll_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tlll.values = true := by
  decide +kernel
theorem c1525tllr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tllr.values = true := by
  decide +kernel
theorem c1525tll_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91323900272432) c1525tlll c1525tllr (by decide +kernel) c1525tlll_closed c1525tllr_closed
theorem c1525tlrl_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tlrl.values = true := by
  decide +kernel
theorem c1525tlrr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tlrr.values = true := by
  decide +kernel
theorem c1525tlr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 92135638436365) c1525tlrl c1525tlrr (by decide +kernel) c1525tlrl_closed c1525tlrr_closed
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1426633035868) c1525tll c1525tlr (by decide +kernel) c1525tll_closed c1525tlr_closed
theorem c1525trll_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525trll.values = true := by
  decide +kernel
theorem c1525trlr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525trlr.values = true := by
  decide +kernel
theorem c1525trl_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 217535798927469) c1525trll c1525trlr (by decide +kernel) c1525trll_closed c1525trlr_closed
theorem c1525trrl_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525trrl.values = true := by
  decide +kernel
theorem c1525trrr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525trrr.values = true := by
  decide +kernel
theorem c1525trr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408017598319742) c1525trrl c1525trrr (by decide +kernel) c1525trrl_closed c1525trrr_closed
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22178728974) c1525trl c1525trr (by decide +kernel) c1525trl_closed c1525trr_closed
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408018280239677) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 712693257
noncomputable def c1526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303bc33f3370f13334c32c0c4f0cfc3030c00c3c30cc300f1
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1526t⟩
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  decide +kernel
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 712693297
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f1033c4c0310cc33330c003c43330cccc3f030000c3303000cc3300c
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f3333ccc0330cc3b330e3c0cf30320c0380ccd30334f0cd33337300e
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0xfcc3300), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 712693337
noncomputable def c1528tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x531b5a1621306cc6e479684c000055a16213000016479684c0531b89e5a1306cc6e279684c0531b91e5a13014c1400e4787114dd00000a0c00530391e585000005a1603000000000000c0051c9000003000000188580c0114d500000f28
noncomputable def c1528tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xc1470000e42500001e5a160540000858858150000000031404c4530002a274005300000140400008580c5016cc4402a27930c6cc2a27964431b30f91e5911b31b6216213000015885884c0531b6216213045374000028f1b31100f91e4c
noncomputable def c1528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 478405033599280) c1528tll c1528tlr
noncomputable def c1528trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x562160c0e000140000303800055a160c0e31b32162161b4c6cc7968586d00532162161b453050000070231b3216216d84c6cc79685b610053216216d84c6cc3e47915931b30a89e4564c6cc0e47915900531e5a16d84014c7968586d
noncomputable def c1528trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3114c0003764cc4530003dd933051c0000240c531b62160c866cc6d88583218c4530002958b14c6d68583218531b91e58c866cc6e47963218531b89e58c866cc4400e44de9b31100f9137a6cc6e27963219b31b5a160c86
noncomputable def c1528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 478360583574394) c1528trl c1528trr
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 215860761584725) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 6 0xf9000e400a8a162179684f91e0e478a89e62161685891e5a27960003c000a0000c0000), (unpackWindows 10 3 6 0x6cc6c531b3114db31131b30014c3051c5305000140000), c1528t⟩
theorem c1528tll_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tll.values = true := by
  decide +kernel
theorem c1528tlr_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tlr.values = true := by
  decide +kernel
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 478405033599280) c1528tll c1528tlr (by decide +kernel) c1528tll_closed c1528tlr_closed
theorem c1528trl_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528trl.values = true := by
  decide +kernel
theorem c1528trr_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528trr.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 478360583574394) c1528trl c1528trr (by decide +kernel) c1528trl_closed c1528trr_closed
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 215860761584725) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 712693357
noncomputable def c1529tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2acacb72db0ac6e00014f0002cb72db02b2bcc4b6c2acaf312db02b2b2dcb6c0ac2807cc1cac6e0001ea00004b7218000000000600a748000180ac6e0001430002f312db0
noncomputable def c1529tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x19562b98ac96558fe62b258538003e250001896e4540006e5b91565583e62b2400000032810001b90ca06aca81fcc44ab2a0573110aca81fcc4401580000a040560f98915
noncomputable def c1529tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741554375748) c1529tll c1529tlr
noncomputable def c1529trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1958800ae5d6562003f9740566e5b9550159896e555956625b9556559b96e5559562b989550158fe625559566e5bac96559896eb240566e5bac90158ae625559563f98955
noncomputable def c1529trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1958800abf36562003efcd85380004832b2b2dc99baacacb7266e6562000efceaca81fc8e22b2bcc499baaca807c8e2000a0001838002cb7260eab2a057238aacaf31266e
noncomputable def c1529tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739405464450) c1529trl c1529trr
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23188585161) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0xfe015c00f9b96f12dbf9857303e625b97312001e00280018000), (unpackWindows 9 3 5 0x55952b2acac595600ac614e56140028000), c1529t⟩
theorem c1529tll_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tll.values = true := by
  decide +kernel
theorem c1529tlr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tlr.values = true := by
  decide +kernel
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741554375748) c1529tll c1529tlr (by decide +kernel) c1529tll_closed c1529tlr_closed
theorem c1529trl_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529trl.values = true := by
  decide +kernel
theorem c1529trr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529trr.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739405464450) c1529trl c1529trr (by decide +kernel) c1529trl_closed c1529trr_closed
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23188585161) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 712693437
noncomputable def c1530tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb0a01f32719760eae8942b0a01f32700004b7218000000000600a7480001800000edc86000560eae894
noncomputable def c1530tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaedcb6c0acbab72db0bb2eadcb6c2ecbd6aedb0bb2e01ab6c0002d6aedb02b2f5abb6c0002ab72db0
noncomputable def c1530tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741821820336) c1530tlll c1530tllr
noncomputable def c1530tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1580000a06ec88075ab86172000ebc2ecbcb72db0bb2eedcb6c0002cb72db02b2f2dcb6c0ac88075ab8
noncomputable def c1530tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1583ad5d159760003ba965d83ad6ee40006e5b9150000000ca040006e432810001576e4558538003e25
noncomputable def c1530tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749662302849) c1530tlrl c1530tlrr
noncomputable def c1530tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741883719088) c1530tll c1530tlr
noncomputable def c1530trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x158356e5759766e5bbc965d8000d55597655dbbc90158356ef259760d5bbc90159576ef240566e5bbc9
noncomputable def c1530trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb0a0000e0aec280757652b0a0000e099766e5b95d0159576e57597655db95d0159b96e574ac28075765
noncomputable def c1530trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749676308829) c1530trll c1530trlr
noncomputable def c1530trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x614e000120cacbcb7266ebb2f2dc99b8acbbb7266e2b2eadc99baecbab7266ebb2eedc99b8acbd6ae66e2b2e01a99baecb806a66e000b2dc983aecb800060e000aadc9838002bb7260ebb2e01d595aecbd6ae66e
noncomputable def c1530tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090190) c1530trl c1530trr
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749677725509) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdcb7576c6ad8eb500eb2dc9db92b72ad5c01a80018000), (unpackWindows 9 3 5 0x5d972b2ecbb005630a7bb0a56140028000), c1530t⟩
theorem c1530tlll_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tlll.values = true := by
  decide +kernel
theorem c1530tllr_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tllr.values = true := by
  decide +kernel
theorem c1530tll_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741821820336) c1530tlll c1530tllr (by decide +kernel) c1530tlll_closed c1530tllr_closed
theorem c1530tlrl_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tlrl.values = true := by
  decide +kernel
theorem c1530tlrr_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tlrr.values = true := by
  decide +kernel
theorem c1530tlr_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749662302849) c1530tlrl c1530tlrr (by decide +kernel) c1530tlrl_closed c1530tlrr_closed
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741883719088) c1530tll c1530tlr (by decide +kernel) c1530tll_closed c1530tlr_closed
theorem c1530trll_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530trll.values = true := by
  decide +kernel
theorem c1530trlr_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530trlr.values = true := by
  decide +kernel
theorem c1530trl_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749676308829) c1530trll c1530trlr (by decide +kernel) c1530trll_closed c1530trlr_closed
theorem c1530trr_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530trr.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090190) c1530trl c1530trr (by decide +kernel) c1530trl_closed c1530trr_closed
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749677725509) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 712693457
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7f3cc0c733c00c3c300cf0f3c
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc0ef03bccd33c7cf13334c32
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 712693497
noncomputable def c1532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c4f3cfcf033c00c3c30f0f333c
noncomputable def c1532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccc32c3c4ccdf334c0e
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1532t⟩
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tl.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tr.values = true := by
  decide +kernel
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1533M : Machine 4 := unpackMachine4 712693537
noncomputable def c1533tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aa2807ab9c55543d5e251d550f578942a8a01eae700004b3218000000000600a74800018000011cc86000550f57894
noncomputable def c1533tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aeab332ca8000acccb2a0aaab332ca8aaaacccb2a2aaaeaf1ca8aaababb32a0002eaf1ca82aababc72a2aeaeaf1ca8
noncomputable def c1533tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733075131560) c1533tlll c1533tllr
noncomputable def c1533tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aaac732cb8aaab2ccb2a2aeacb32ca82aab1ccb2e0002cb32ca82aab1ccb2a2aaac732ca8abab1ccb2a0aaacb32ca8
noncomputable def c1533tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x514e000f4940005e39915000199664540000003281aaab2ccb2e0055000028175540000a040006643281
noncomputable def c1533tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733041863864) c1533tlrl c1533tlrr
noncomputable def c1533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745745576) c1533tll c1533tlr
noncomputable def c1533trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15555d9995501559966b255556659ac9015576665540555e39ac955543d5d9140555d99ac955557666b255555e39ac9
noncomputable def c1533trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15570003ae955559966555d556659955555d99665555575e39955015578e65555555e39955755578e65540556659955
noncomputable def c1533trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015779985749) c1533trll c1533trlr
noncomputable def c1533trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aaaeaec566000b2cc943aaaa807a75e2aababb1598002b33250eaa8a0000e08002800050eabaa0001438002c73250e
noncomputable def c1533trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x514e000120caaacb32566aaab2cc9598aaac732566aaababc5598aaab332566aaaaccc959aaaac732566
noncomputable def c1533trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733075150182) c1533trrl c1533trrr
noncomputable def c1533tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529858) c1533trl c1533trr
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465942112945) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xf59966f1cdd991eaf2cca3993332d5e3abb00018000), (unpackWindows 12 3 5 0xabab5554aaaaaae7554aaa805528a7aa8a55140028000), c1533t⟩
theorem c1533tlll_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tlll.values = true := by
  decide +kernel
theorem c1533tllr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tllr.values = true := by
  decide +kernel
theorem c1533tll_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733075131560) c1533tlll c1533tllr (by decide +kernel) c1533tlll_closed c1533tllr_closed
theorem c1533tlrl_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tlrl.values = true := by
  decide +kernel
theorem c1533tlrr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tlrr.values = true := by
  decide +kernel
theorem c1533tlr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733041863864) c1533tlrl c1533tlrr (by decide +kernel) c1533tlrl_closed c1533tlrr_closed
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745745576) c1533tll c1533tlr (by decide +kernel) c1533tll_closed c1533tlr_closed
theorem c1533trll_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533trll.values = true := by
  decide +kernel
theorem c1533trlr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533trlr.values = true := by
  decide +kernel
theorem c1533trl_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015779985749) c1533trll c1533trlr (by decide +kernel) c1533trll_closed c1533trlr_closed
theorem c1533trrl_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533trrl.values = true := by
  decide +kernel
theorem c1533trrr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533trrr.values = true := by
  decide +kernel
theorem c1533trr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733075150182) c1533trrl c1533trrr (by decide +kernel) c1533trrl_closed c1533trrr_closed
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529858) c1533trl c1533trr (by decide +kernel) c1533trl_closed c1533trr_closed
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465942112945) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 712693557
noncomputable def c1534tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c7333c300c400f10ccc33330000c3f03000cc0333c
noncomputable def c1534tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cf300e0cc3b330e333373032333c4f0cd03334300e
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0xfcc3300), c1534t⟩
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534tl.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534tr.values = true := by
  decide +kernel
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 712701217
noncomputable def c1535tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbc6787bdf82f19bdef7e02c6787bdf82f198def7e0bc6601bdf80b198def7e02c66f7bdf82f1980037e02c6787e1f40b1980037e02c6637e1f40000000018029d20000600b1980787d02c66f7e1f40b19806f7e0
noncomputable def c1535tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5b8df8a45000b8a32ea40028df8a452a8a01e28740550f146150000fc518554538003c2500018a30a04000000328100014630a06f19bf0f7e0bc663c3df80b19bf0f7e001540000a04000628c615
noncomputable def c1535tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762775140320) c1535tll c1535tlr
noncomputable def c1535trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800050e000afc51974aa2800038201623c3f134058e1efc4d2de387bf134058bf0fc4d0162f7bf1340588defc4d2de237bf134058806fc4d016ef7e2914002e1f8a452de201bf134b78bdefc4d
noncomputable def c1535trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb78e1f89d32de2f7e274c058e1f89d32de237e274cb7880789d3016237e274c058bdf89d30162fc526cd453800048301623c526cc002bf148b2000a3c522c805b8f148b2016efc522c805880789d3
noncomputable def c1535tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 774424754) c1535trl c1535trr
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736070213) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x187e1efc0df800f0fc5078a3f0f1e1f87bdef78def00df8a300018000), (unpackWindows 8 3 5 0x16e5bc405880aa514e55140028000), c1535t⟩
theorem c1535tll_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535tll.values = true := by
  decide +kernel
theorem c1535tlr_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535tlr.values = true := by
  decide +kernel
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762775140320) c1535tll c1535tlr (by decide +kernel) c1535tll_closed c1535tlr_closed
theorem c1535trl_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535trl.values = true := by
  decide +kernel
theorem c1535trr_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535trr.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 774424754) c1535trl c1535trr (by decide +kernel) c1535trl_closed c1535trr_closed
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736070213) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 712709217
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc3bc33cc38c0e0c38f0ef3370f1333703100c3c3003c4c32
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 1992717217
noncomputable def c1537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc700d0fc73f13fc703103c40f000c3c30c3c30f1
noncomputable def c1537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc330c3f30f333bccef334c323038c33
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1537t⟩
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tl.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tr.values = true := by
  decide +kernel
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 3272717217
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3cc0ef0cf30ff3370f1333703100c3c3003c4c32
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 4552717217
noncomputable def c1539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323337ccdc0c80f100c3c30c0c70f1
noncomputable def c1539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3fc33c3c8c0e30ccc0f
noncomputable def c1539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1539tl c1539tr
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1539t⟩
theorem c1539tl_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tl.values = true := by
  decide +kernel
theorem c1539tr_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tr.values = true := by
  decide +kernel
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1539tl c1539tr (by decide +kernel) c1539tl_closed c1539tr_closed
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 10952717217
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33032003c700f13c3340331000c3f030300c70331
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f3c0ccf00f0cc3f0c0e0c03b300e03038cc0e
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30ccc00), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 16072717217
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334cf1f3c40f100c3c30c0c70f1
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3330c8c0ef03833f
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 17352717217
noncomputable def c1542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30c80f100c3c30c0c70f1
noncomputable def c1542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3ff3c8c0ef0cc33f
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1542t⟩
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tl.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tr.values = true := by
  decide +kernel
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 22472717217
noncomputable def c1543tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c033f0fc3c03cf03f3c0ff300c3c3f030000c0f0303ccc0f0f0
noncomputable def c1543tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf1cf3c40cf1333c7ccf1003c4c0f10ffc0fff0300c7c0f1
noncomputable def c1543tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1543tlll c1543tllr
noncomputable def c1543tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cdcc334c30d33c34c0cd33fc7cff1ff3c4c3f1f0fc4c00d
noncomputable def c1543tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd0cf34fccdff33403cdf33343ccdfc3340ccd333373ccd
noncomputable def c1543tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1543tlrl c1543tlrr
noncomputable def c1543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1543tll c1543tlr
noncomputable def c1543trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc38f30e0c03b300e0cc383fcdcff340fcd3cf37f3cd33f373032
noncomputable def c1543trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330333c0cf33cecff383033ffc3b30ce0fc3b3f0e3fc3b3cce
noncomputable def c1543trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c1543trll c1543trlr
noncomputable def c1543trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cfc0f330fccf3f33cccccf333cf0cc03330cccff333
noncomputable def c1543trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcffcf3f0fcff3f3ffccfc0f3f0ccff333f3ccfccf3f
noncomputable def c1543trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246591) c1543trrl c1543trrr
noncomputable def c1543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c1543trl c1543trr
noncomputable def c1543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c1543tl c1543tr
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c1543t⟩
theorem c1543tlll_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tlll.values = true := by
  decide +kernel
theorem c1543tllr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tllr.values = true := by
  decide +kernel
theorem c1543tll_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1543tlll c1543tllr (by decide +kernel) c1543tlll_closed c1543tllr_closed
theorem c1543tlrl_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tlrl.values = true := by
  decide +kernel
theorem c1543tlrr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tlrr.values = true := by
  decide +kernel
theorem c1543tlr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1543tlrl c1543tlrr (by decide +kernel) c1543tlrl_closed c1543tlrr_closed
theorem c1543tl_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1543tll c1543tlr (by decide +kernel) c1543tll_closed c1543tlr_closed
theorem c1543trll_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543trll.values = true := by
  decide +kernel
theorem c1543trlr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543trlr.values = true := by
  decide +kernel
theorem c1543trl_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c1543trll c1543trlr (by decide +kernel) c1543trll_closed c1543trlr_closed
theorem c1543trrl_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543trrl.values = true := by
  decide +kernel
theorem c1543trrr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543trrr.values = true := by
  decide +kernel
theorem c1543trr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246591) c1543trrl c1543trrr (by decide +kernel) c1543trrl_closed c1543trrr_closed
theorem c1543tr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c1543trl c1543trr (by decide +kernel) c1543trl_closed c1543trr_closed
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c1543tl c1543tr (by decide +kernel) c1543tl_closed c1543tr_closed
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 712733537
noncomputable def c1544tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c1544tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff303103c73fc33f3cfc0ff0ffc
noncomputable def c1544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1544tll c1544tlr
noncomputable def c1544trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f703dcfc4ff1ffc40fd
noncomputable def c1544trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f338fceff38c0e3ff7ffd30c8cce
noncomputable def c1544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1544trl c1544trr
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1544t⟩
theorem c1544tll_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tll.values = true := by
  decide +kernel
theorem c1544tlr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tlr.values = true := by
  decide +kernel
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1544tll c1544tlr (by decide +kernel) c1544tll_closed c1544tlr_closed
theorem c1544trl_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544trl.values = true := by
  decide +kernel
theorem c1544trr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544trr.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1544trl c1544trr (by decide +kernel) c1544trl_closed c1544trr_closed
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 712773237
noncomputable def c1545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f303cccf300cc00c3c3000330cc
noncomputable def c1545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc323038cfdc0c40f1c3c7cfd
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1545t⟩
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tl.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tr.values = true := by
  decide +kernel
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 712773257
noncomputable def c1546tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3cf000c3c3033c03f0
noncomputable def c1546tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7031cf30fccff300f1
noncomputable def c1546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1546tll c1546tlr
noncomputable def c1546trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fdffc703d03f4cfd
noncomputable def c1546trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff38ccefff4c32303bcce
noncomputable def c1546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1546trl c1546trr
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1546t⟩
theorem c1546tll_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tll.values = true := by
  decide +kernel
theorem c1546tlr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tlr.values = true := by
  decide +kernel
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1546tll c1546tlr (by decide +kernel) c1546tll_closed c1546tlr_closed
theorem c1546trl_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546trl.values = true := by
  decide +kernel
theorem c1546trr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546trr.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1546trl c1546trr (by decide +kernel) c1546trl_closed c1546trr_closed
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 712773277
noncomputable def c1547tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c3c3003c3cf0
noncomputable def c1547tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c40f1cf30fccff330f1
noncomputable def c1547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1547tll c1547tlr
noncomputable def c1547trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb3fd3ff7ffd33f7cfdc0f40fdc3f43fd
noncomputable def c1547trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33cf38fceff3bcce033b0ce33383ce
noncomputable def c1547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1547trl c1547trr
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1547t⟩
theorem c1547tll_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tll.values = true := by
  decide +kernel
theorem c1547tlr_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tlr.values = true := by
  decide +kernel
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1547tll c1547tlr (by decide +kernel) c1547tll_closed c1547tlr_closed
theorem c1547trl_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547trl.values = true := by
  decide +kernel
theorem c1547trr_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547trr.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1547trl c1547trr (by decide +kernel) c1547trl_closed c1547trr_closed
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 712773337
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5500002810000000ca04002de4caa8000acac6aa0002c6b1aa800011abc6000550ef261400000000600a7480001800000cabc600aa2807791c
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x514e000120c002800050e000acabd438002c6af50e015526562f405556358bd00012655e540005635795514e000ee94aa28000382
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1deb1ac9951de51ac5958c6af655f79300018000), (unpackWindows 5 3 5 0xaa514e55140028000), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 712773357
noncomputable def c1549tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc03cf0cf3c330f0000c3f0300c3c00cf0
noncomputable def c1549tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc4c031003c433cc03fc03ff0cffc333cc
noncomputable def c1549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1549tll c1549tlr
noncomputable def c1549trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff4ccfd00ff4c0fd300f40f3d33cf4f0fd
noncomputable def c1549trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cc33ce0ff3830ce33ff730320c0383cce
noncomputable def c1549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1549trl c1549trr
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 5 3 2 0xfcc3300), c1549t⟩
theorem c1549tll_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tll.values = true := by
  decide +kernel
theorem c1549tlr_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tlr.values = true := by
  decide +kernel
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1549tll c1549tlr (by decide +kernel) c1549tll_closed c1549tlr_closed
theorem c1549trl_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549trl.values = true := by
  decide +kernel
theorem c1549trr_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549trr.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1549trl c1549trr (by decide +kernel) c1549trl_closed c1549trr_closed
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 712773377
noncomputable def c1550tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333ccffc3c0cf3303f0cfc0cf000c3c30f3c0ff0
noncomputable def c1550tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f4ff1ffc703dc3c43f1ff3303103c73f1
noncomputable def c1550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1550tll c1550tlr
noncomputable def c1550trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03830e3ccbf323038c320cc8ffd0ff73fdfff7332
noncomputable def c1550trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf3f338fce3c3bf0e333bfce
noncomputable def c1550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1550trl c1550trr
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1550t⟩
theorem c1550tll_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tll.values = true := by
  decide +kernel
theorem c1550tlr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tlr.values = true := by
  decide +kernel
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1550tll c1550tlr (by decide +kernel) c1550tll_closed c1550tlr_closed
theorem c1550trl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550trl.values = true := by
  decide +kernel
theorem c1550trr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550trr.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1550trl c1550trr (by decide +kernel) c1550trl_closed c1550trr_closed
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 712773437
noncomputable def c1551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccff0cfc00c3c30f0f3cfc
noncomputable def c1551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc323038cfdc0c40f1c3c7cfd
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1551t⟩
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tl.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tr.values = true := by
  decide +kernel
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 712773457
noncomputable def c1552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303bc33f3f70f133f4c32c0c4ffcfff03fc00c3c30cff00f1
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1552t⟩
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  decide +kernel
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 712773477
noncomputable def c1553tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3cf000c3c3033c03f0
noncomputable def c1553tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7031cff0ffcfff00f1
noncomputable def c1553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1553tll c1553tlr
noncomputable def c1553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338ffd0ff73fd33f7ff1c0f70fdf3f7ffd
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1553t⟩
theorem c1553tll_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tll.values = true := by
  decide +kernel
theorem c1553tlr_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tlr.values = true := by
  decide +kernel
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1553tll c1553tlr (by decide +kernel) c1553tll_closed c1553tlr_closed
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tr.values = true := by
  decide +kernel
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 712773537
noncomputable def c1554tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3cf000c3c3033c03f0
noncomputable def c1554tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7031cff0ffcfff00f1
noncomputable def c1554tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1554tll c1554tlr
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338ffd0ff73fd33f7ff1c0f70fdf3f7ffd
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1554t⟩
theorem c1554tll_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tll.values = true := by
  decide +kernel
theorem c1554tlr_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tlr.values = true := by
  decide +kernel
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1554tll c1554tlr (by decide +kernel) c1554tll_closed c1554tlr_closed
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 712773557
noncomputable def c1555tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3cf000c3c3033c03f0
noncomputable def c1555tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7031cff0ffcfff00f1
noncomputable def c1555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1555tll c1555tlr
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338ffd0ff73fd33f7ff1c0f70fdf3f7ffd
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1555t⟩
theorem c1555tll_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tll.values = true := by
  decide +kernel
theorem c1555tlr_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tlr.values = true := by
  decide +kernel
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1555tll c1555tlr (by decide +kernel) c1555tll_closed c1555tlr_closed
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 712781217
noncomputable def c1556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303dc3f4ff10fc73f1ffc70f133c703100c3c3003c7cf1
noncomputable def c1556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef0cfccef038cce3f3bffd30cb3fdf3f43fd3ff4c0e
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1556t⟩
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tl.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tr.values = true := by
  decide +kernel
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 3272789217
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbcfdc3f4cfd30cb0f1c0f703100c3c3003c40fd
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfff3bc33f03c3cecf3bff2cfc8ff23038fce
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 4552789217
noncomputable def c1558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c83f2c3f4cfdf3f40f1c3c403100c3c30c0c40fd
noncomputable def c1558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cfceff3bc3330383ce3fcbff2c03b3ce
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1558t⟩
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tl.values = true := by
  decide +kernel
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tr.values = true := by
  decide +kernel
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 5832789217
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c83f2c3f4cfdf3f40f1c3c7c3000c0c30c0c40fd
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00cfc33c03f3ce3f38c0e3fcbff20f3bfce
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 10952789217
noncomputable def c1560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fc8c3233f7cfd0fcb0f103f703100c3c3003c70fd
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3f3bfcef0cff0e0f3b30e303830e3c3b3ce
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1560t⟩
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tl.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 16072789217
noncomputable def c1561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf230cbc3233f40fdc3f7cfdc0f40f1c3c703100c3c30f0c7c3d
noncomputable def c1561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccffff3b3ce3f3bc33f338c0e3338ff20fcb3f2ffc83ce
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1561t⟩
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tl.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tr.values = true := by
  decide +kernel
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 17352789217
noncomputable def c1562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320fcb0fd33f7cfd03c70f100c3c30c0c40fd
noncomputable def c1562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcfceff3bc33f0383ce3fcbff2303b3ce
noncomputable def c1562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1562tl c1562tr
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1562t⟩
theorem c1562tl_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tl.values = true := by
  decide +kernel
theorem c1562tr_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tr.values = true := by
  decide +kernel
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1562tl c1562tr (by decide +kernel) c1562tl_closed c1562tr_closed
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 18632789217
noncomputable def c1563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320fcb0fd33f7cfd03c70f100c3c30c0c40fd
noncomputable def c1563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fffcef0cfc3f0f3b3ce3fcbff23038fce
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1563t⟩
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tl.values = true := by
  decide +kernel
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tr.values = true := by
  decide +kernel
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 16072797217
noncomputable def c1564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffcc0ef0cf3fff3f70f133f703100c3c3003c4c32
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1564t⟩
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  decide +kernel
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 18632797217
noncomputable def c1565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f40f100c3c30c0c70f1
noncomputable def c1565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff0cfc3f33fc3ff
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1565t⟩
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tl.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tr.values = true := by
  decide +kernel
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 1032677257
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c4ccc00c00f0c3c3ccc
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33333bcce00ccc323fc7ff1c034c0e
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 1032693257
noncomputable def c1567tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c40cf1cc330c031003c43330cccc33030000c0303000cc030cc
noncomputable def c1567tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330e3c0cc300ecc038330e03334cccd3003400cd303373032
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1567t⟩
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tl.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tr.values = true := by
  decide +kernel
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 1032717257
noncomputable def c1568tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb8c36aa000063177142a8a0026470055030d71400000000600000560918000018c346000004317714
noncomputable def c1568tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1540c630d405536b0c252a9c00630d400061b58150000000ca0400041232810001868ca054590000c25
noncomputable def c1568tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014401) c1568tll c1568tlr
noncomputable def c1568trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb5825438aa28000382000a00014380074318c5d01558c630d40075618c5d001c0c631740076318c5d
noncomputable def c1568trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a8a0061b2c00043186bb00018c61aec002e318bab514e000120c00036b0483000b5862eac05503186bb
noncomputable def c1568tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 774952206) c1568trl c1568trr
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22887369781) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x318c43180631586000c61b56d618c36b048000), (unpackWindows 4 3 5 0x15455140028000), c1568t⟩
theorem c1568tll_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tll.values = true := by
  decide +kernel
theorem c1568tlr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tlr.values = true := by
  decide +kernel
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014401) c1568tll c1568tlr (by decide +kernel) c1568tll_closed c1568tlr_closed
theorem c1568trl_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568trl.values = true := by
  decide +kernel
theorem c1568trr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568trr.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 774952206) c1568trl c1568trr (by decide +kernel) c1568trl_closed c1568trr_closed
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22887369781) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 1032773257
noncomputable def c1569tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330ff0ffc03f000c0cf0f3c33f0
noncomputable def c1569tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c7fcc0f333cc3f33031
noncomputable def c1569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1569tll c1569tlr
noncomputable def c1569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338ffd0ff73fd03f4ff1ffc703dc3f7ffd
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1569t⟩
theorem c1569tll_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tll.values = true := by
  decide +kernel
theorem c1569tlr_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tlr.values = true := by
  decide +kernel
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1569tll c1569tlr (by decide +kernel) c1569tll_closed c1569tlr_closed
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tr.values = true := by
  decide +kernel
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 1032797257
noncomputable def c1570tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcccc33003cc30f333ff0000c00ff00ffc030cc
noncomputable def c1570tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303fdc03f4c0fd00ff4c03d300c400f103fc400fd
noncomputable def c1570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c1570tll c1570tlr
noncomputable def c1570trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f30cf383fce3c0cf303203ff70ffd33ff4300e
noncomputable def c1570trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcccff30ffcf33f300fccc3f30cfcc0ff3
noncomputable def c1570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c1570trl c1570trr
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1570t⟩
theorem c1570tll_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570tll.values = true := by
  decide +kernel
theorem c1570tlr_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570tlr.values = true := by
  decide +kernel
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c1570tll c1570tlr (by decide +kernel) c1570tll_closed c1570tlr_closed
theorem c1570trl_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570trl.values = true := by
  decide +kernel
theorem c1570trr_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570trr.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c1570trl c1570trr (by decide +kernel) c1570trl_closed c1570trr_closed
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 1032653337
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3281002d3d515d005600002810001aa2b360ac7a673d442b1f39cf51000b2754574015939ea8f0002cf54eb0015899ea8f0ac28009d1c00000000600056013aa14000a9d53ac0ac78133d44
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x63e299ce7ad8f8ce739eb63e200267ac002ea8a666614e000120d8f881339eb2b1e99ea348002800060e2b1e04ea3480564f547a90001aa76c5405627547a92b0a0000e08ac7ce7a8d2
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85299841) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x139e933d013a9ea89d52739a6730267aa280048000), (unpackWindows 5 3 5 0x158f015856140028000), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85299841) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 1032709337
noncomputable def c1572tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xada1991500000cd6c3281000004da19915000ac000002810158f4da15b6c0158fada15b6c000000000328100005856d0cb000000b4335b1c00005026d0cb0000ac00136814000000000018000000866b61800158500009b1c000acb42b683c
noncomputable def c1572tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x7ada19acb2b1fb856d0aab000074da19acb2b0a7000004830158f4da0adf20158fada0adf22b1fb026d0aab0158f4da19e56000050000060e00005866b660e01585000003822b1fc026d05652b1fc856d056500000b43323820158fada19e56
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 741757638617) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0xada194da19866b6b42b600136b4335ada154da15856d0026d00000900000), (unpackWindows 5 4 5 0x158f000ac015850000500000), c1572t⟩
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 3) c1572tl.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 3) c1572tr.values = true := by
  decide +kernel
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 3) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 741757638617) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 1032733337
noncomputable def c1573tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e9d515d000bcf545742b1e9d4f510ac7cf53d440001aa2b170002a754eb0000b3d53ac0056013aa140000000060000051581802b0a00274700566a7aa3c
noncomputable def c1573tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x63e204ea74d8f8ea7a9d32b1e9d522a8ac7cf548aa614e000120cac28000382000a00018380006a9db950000000ca040002b032810159aa29f84002d15860e
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085449857) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x353d013aa2b13d513aa4f534ea7aa280048000), (unpackWindows 5 3 5 0x158f015856140028000), c1573t⟩
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573tl.values = true := by
  decide +kernel
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573tr.values = true := by
  decide +kernel
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085449857) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 1032773337
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca04002b2b1aa8000b1ac6aa00550000281015404c9850aa2800991c0000000060000032af18000011abc600002a64caa8
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14538000483000a0001438002b2af50e000b1abd43805556358bd00012655e540005635795015526562f4aa28000382
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b1ac99502651ac5958c6af655e99300048000), (unpackWindows 4 3 5 0x15455140028000), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 2) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 2) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 2) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 1032797337
noncomputable def c1575tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x65d78950001970ca0400051d78950000000ca04055467973401540000a040004523281000a9a3aea000047797142a8a00268700006f2e180000000006000005e29180015404d1c50002cf2eba8
noncomputable def c1575tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaa6de33cf30000ebc520c002de3bcab2a9b78ef998002ef2e50e2a9b78cf9994538000483000b78a5438aa28000382000a00014394de3af19cd015519e5ae405547796b95378ebc67b4002cf2e50e
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22878821797) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2f1dc7798cf3975e8eb8134bc66ebc77974f2e4d1d78a40048000), (unpackWindows 5 3 5 0x154d015455140028000), c1575t⟩
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 2) c1575tl.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 2) c1575tr.values = true := by
  decide +kernel
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 2) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22878821797) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 1032653357
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333038ccecc3700d0c34c320fc40f1c3c4ccc00c00f0c0c73f1
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 1032661357
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf30d30c8c0e03c70f100c0cccc0c430d
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 1032701357
noncomputable def c1578tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000281000b36b6910002d26da44000ada4e910002a5ada4400000000600aa28009a1c016e04b6910002b5ada44
noncomputable def c1578tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2a68eba90000d6d1c540004db4715000149d1c54000368e71500014738a04000368e28100013a38a040550134715
noncomputable def c1578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1578tll c1578tlr
noncomputable def c1578trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14538000483000ad6d22e8002cdb48ba000b49d22e805b81348ba2a8a0000e08002800050e000ada3a2e8002a5b48ba
noncomputable def c1578trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x58b6936d30162d6b5b4c058cdad6d3016349b5b4c058812d6d30162d6d26ec058cdb49bb2de20025b4c058a5ad6d3
noncomputable def c1578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23796074939) c1578trl c1578trr
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 710625117) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x293a4db46b6896d009a36936d1d49b66d6b5ad4b5a04b40048000), (unpackWindows 5 3 5 0xb7015455140028000), c1578t⟩
theorem c1578tll_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tll.values = true := by
  decide +kernel
theorem c1578tlr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tlr.values = true := by
  decide +kernel
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1578tll c1578tlr (by decide +kernel) c1578tll_closed c1578tlr_closed
theorem c1578trl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trl.values = true := by
  decide +kernel
theorem c1578trr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trr.values = true := by
  decide +kernel
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23796074939) c1578trl c1578trr (by decide +kernel) c1578trl_closed c1578trr_closed
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 710625117) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 1032733357
noncomputable def c1579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef0cf3fdccf43fd30c80f1c3c4ccc00c0cf0c0c433d
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1579t⟩
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  decide +kernel
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 1032741357
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc0ef03bf3dccf4f3d30cbcf1c3c4cf1c0c40303333ccc03c433d
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 1032773357
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc4c031003c430cc0ffc33ff0cc33333f0cf3c033f0033c000300c3c330f00f3c00ff0
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0cc33ce0ff3830cecc0c8300e0f3380ffd00ff4c3fd303f4c03d00cf4c33d333f4cffd
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 1032781357
noncomputable def c1582tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf13f3c7c0f1033c43cf1300c400f1000c030cccc330c0f1
noncomputable def c1582tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc330e3cc3bf30ecc0c8300e00cf4c33df0cf7300e
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1582t⟩
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tl.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tr.values = true := by
  decide +kernel
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 1032645377
noncomputable def c1583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc0e0c3b30e03c70f100c0cccc0c4c32
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1583t⟩
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  decide +kernel
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 3592645397
noncomputable def c1584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3cc0ef0cc30f03c70f100c0cccc0c4c32
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1584t⟩
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  decide +kernel
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 16392645397
noncomputable def c1585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffc33303bc0e0cffcf1c3c4cf1c0c40303333ccc03c4c32
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1585t⟩
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  decide +kernel
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 17672645397
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb0f130cb03100c0cccf3300f1
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3ff3c8c0ef0cc33f
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 22792645397
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf13f3c7c0f1033c43cf1300c400f1000c030cccc330c0f1
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cfcf03300cfcc33f0cc38f30ecc0c8300ecc03bf30e
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 2) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 2) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 2) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 1032693437
noncomputable def c1588tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x185d8000fa466583bc2650ac28009d9ccb0a002767000053b418000000000600bbf800018000010ed06000560ef0994
noncomputable def c1588tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb0ed3ac0accabb4eb0cb32aed3ac32ccdef0eb0cb3201abac0002def0eb02b337bc3ac0002abb4eb0
noncomputable def c1588tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 742090256048) c1588tlll c1588tllr
noncomputable def c1588tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b0a01c1fb0ac98077bc0cb2601def032ccd3b4eb0cb330ed3ac0002d3b4eb02b334ed3ac18578003bc0
noncomputable def c1588tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b0a01de0f4000769da156658000f2a4000768328101580000a0599600002810000000ca040005e1da15
noncomputable def c1588tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3488184993772) c1588tlrl c1588tlrr
noncomputable def c1588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 742160813744) c1588tll c1588tlr
noncomputable def c1588trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1996769dcd1015978773459965e1dcd10159da773440560d5dcd166583bdf3040560ef784d66583bde1359960d5dcd1
noncomputable def c1588trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b0a0000e09996769da656176000e1f59965e1da65015835769959960d5da6501597876994056769da65
noncomputable def c1588trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1758252250461) c1588trll c1588trlr
noncomputable def c1588trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcb3201a99db2cc807765e2b3201a99d8002c3b460e000a000183b2cc800060e000aaed1838002d3b460e
noncomputable def c1588trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x614e000120caccd3b4676cb334ed19d8accc3b4676cb337bc19d8accabb4676cb32aed19db2ccc3b4676
noncomputable def c1588trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 742189368950) c1588trrl c1588trrr
noncomputable def c1588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3488184533890) c1588trl c1588trr
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3488185022525) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xed3b78746ae8ef700ef4ed21da2bb4bde001a80018000), (unpackWindows 9 3 5 0x30bbcb32566599600accb0a56140028000), c1588t⟩
theorem c1588tlll_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tlll.values = true := by
  decide +kernel
theorem c1588tllr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tllr.values = true := by
  decide +kernel
theorem c1588tll_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 742090256048) c1588tlll c1588tllr (by decide +kernel) c1588tlll_closed c1588tllr_closed
theorem c1588tlrl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tlrl.values = true := by
  decide +kernel
theorem c1588tlrr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tlrr.values = true := by
  decide +kernel
theorem c1588tlr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3488184993772) c1588tlrl c1588tlrr (by decide +kernel) c1588tlrl_closed c1588tlrr_closed
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 742160813744) c1588tll c1588tlr (by decide +kernel) c1588tll_closed c1588tlr_closed
theorem c1588trll_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trll.values = true := by
  decide +kernel
theorem c1588trlr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trlr.values = true := by
  decide +kernel
theorem c1588trl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1758252250461) c1588trll c1588trlr (by decide +kernel) c1588trll_closed c1588trlr_closed
theorem c1588trrl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trrl.values = true := by
  decide +kernel
theorem c1588trrr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trrr.values = true := by
  decide +kernel
theorem c1588trr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 742189368950) c1588trrl c1588trrr (by decide +kernel) c1588trrl_closed c1588trrr_closed
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3488184533890) c1588trl c1588trr (by decide +kernel) c1588trl_closed c1588trr_closed
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3488185022525) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1589M : Machine 4 := unpackMachine4 1032701437
noncomputable def c1589tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb7dc62c8b02df601c62c0b7d806c8b02df638b22c0b7db22c8b0516e0003690b7d80038b000000000600b7d80001802a8a0026e7337d80038b0
noncomputable def c1589tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x337dc6318b0000a3656f30b7db2318b0cdf6c8c62c0b7dc6318b0cdf716462c0b7d8e318b02df636462c337d8d918b02df716462c337d8e318b0
noncomputable def c1589tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538382428336) c1589tlll c1589tllr
noncomputable def c1589tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5bb22cdd42e6ec8b375005bc58cdd4016e38b3750b9b8e2cdd4016e01b3750b9b806cdd4000ac656f30002c595bcc01731656f3005b8d8cdd4
noncomputable def c1589tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x318e715000ac63b2a40550d8c71500011631c54055458c7150000c638a0400031ce2812e6f18b375005500002810000000ca040000d8c715
noncomputable def c1589tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24635428308) c1589tlrl c1589tlrr
noncomputable def c1589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24844524492) c1589tll c1589tlr
noncomputable def c1589trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c58c765016e000d9b4002c62c65d2a8b18b197405cc62c65d017238b1974002b22c65d2a8a01b19740028e2c65d2a8a38b1974aa2b22c65d
noncomputable def c1589trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb9b8e3166d016ec8c59b545bc59166d016e38c59b545b8e3166d016e36459b545b8d9166d016e01c59b545b807166d2e6e01c59b405bc59166d
noncomputable def c1589trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1398951392877) c1589trll c1589trlr
noncomputable def c1589trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5cc58c9ba000ac63a6e80028d8c9ba017236326e8002c58c9ba2e6f18c59b4aa280003822e6ec8c59b405bc63166d516f18c59b4002800050e
noncomputable def c1589trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1671632aec059c62cab32e6718b2acc0598d8cabb2e6638b2acc059b22cab3016601b2accb99806cab3016638b2accb99b22cab3
noncomputable def c1589trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1396803896451) c1589trrl c1589trrr
noncomputable def c1589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1399004010093) c1589trl c1589trr
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671532637) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x118c59188e318b223644038b18e8c58c8b0716458c1b1801b00018000), (unpackWindows 8 3 5 0x1725cdd45b80b7015455140028000), c1589t⟩
theorem c1589tlll_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tlll.values = true := by
  decide +kernel
theorem c1589tllr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tllr.values = true := by
  decide +kernel
theorem c1589tll_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538382428336) c1589tlll c1589tllr (by decide +kernel) c1589tlll_closed c1589tllr_closed
theorem c1589tlrl_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tlrl.values = true := by
  decide +kernel
theorem c1589tlrr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tlrr.values = true := by
  decide +kernel
theorem c1589tlr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24635428308) c1589tlrl c1589tlrr (by decide +kernel) c1589tlrl_closed c1589tlrr_closed
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24844524492) c1589tll c1589tlr (by decide +kernel) c1589tll_closed c1589tlr_closed
theorem c1589trll_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589trll.values = true := by
  decide +kernel
theorem c1589trlr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589trlr.values = true := by
  decide +kernel
theorem c1589trl_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1398951392877) c1589trll c1589trlr (by decide +kernel) c1589trll_closed c1589trlr_closed
theorem c1589trrl_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589trrl.values = true := by
  decide +kernel
theorem c1589trrr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589trrr.values = true := by
  decide +kernel
theorem c1589trr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1396803896451) c1589trrl c1589trrr (by decide +kernel) c1589trrl_closed c1589trrr_closed
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1399004010093) c1589trl c1589trr (by decide +kernel) c1589trl_closed c1589trr_closed
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671532637) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 1032709437
noncomputable def c1590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4cfc00c3c30f0f3cfc
noncomputable def c1590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccf0efc3830ef334c32303b30e
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1590t⟩
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tl.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tr.values = true := by
  decide +kernel
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 1032773437
noncomputable def c1591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccff0cfc00c3c30f0f3cfc
noncomputable def c1591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc323038cfdc0c40f1c3c7cfd
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1591t⟩
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  decide +kernel
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 1032781437
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d3fc7ff10fc4cf1f3c73f103c7cfcc0c7c3c00c3c3033f30f1
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc33f33bc0e3338fce30c8ffdfff43fd33f7cfdcff4c0e
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 1032781457
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f7c3d3fc43f1cfc7ff133c40f1c3c7cfc00c0cfcc0c7cf1
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc33f33bc0e3338fce30c8ffdfff43fd33f7cfdcff4c0e
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 1032653537
noncomputable def c1594tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3fc3ff000f03f000c00f0c3c33f0
noncomputable def c1594tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffcc0c73fc33f3cfc0ff0ffc
noncomputable def c1594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1594tll c1594tlr
noncomputable def c1594trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf370cd0f37ff10fc73f13fc700d
noncomputable def c1594trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff38cceff34c32303bcce
noncomputable def c1594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1594trl c1594trr
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1594t⟩
theorem c1594tll_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tll.values = true := by
  decide +kernel
theorem c1594tlr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tlr.values = true := by
  decide +kernel
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1594tll c1594tlr (by decide +kernel) c1594tll_closed c1594tlr_closed
theorem c1594trl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594trl.values = true := by
  decide +kernel
theorem c1594trr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594trr.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1594trl c1594trr (by decide +kernel) c1594trl_closed c1594trr_closed
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 1032661537
noncomputable def c1595tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f0ff000c03f0cfc3ff0
noncomputable def c1595tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc70313ff3ffc00c40f1
noncomputable def c1595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1595tll c1595tlr
noncomputable def c1595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338fcd0f373cd0337ff1003700dc337fcd
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1595t⟩
theorem c1595tll_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tll.values = true := by
  decide +kernel
theorem c1595tlr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tlr.values = true := by
  decide +kernel
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1595tll c1595tlr (by decide +kernel) c1595tll_closed c1595tlr_closed
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  decide +kernel
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 1032669537
noncomputable def c1596tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30fc33f3cfc3fc3ff000c03f0cfc00fc
noncomputable def c1596tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c40f13ff3ffc00c70f1
noncomputable def c1596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1596tll c1596tlr
noncomputable def c1596trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3bfcd00c8c320f373cdc0340cdc334fcd
noncomputable def c1596trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccfceff38c33f3383ce033b0ce333b3ce
noncomputable def c1596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1596trl c1596trr
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1596t⟩
theorem c1596tll_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tll.values = true := by
  decide +kernel
theorem c1596tlr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tlr.values = true := by
  decide +kernel
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1596tll c1596tlr (by decide +kernel) c1596tll_closed c1596tlr_closed
theorem c1596trl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596trl.values = true := by
  decide +kernel
theorem c1596trr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596trr.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1596trl c1596trr (by decide +kernel) c1596trl_closed c1596trr_closed
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 1032693537
noncomputable def c1597tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aaaa6ecca82aaa0026e72aaa8009b9c2aaa9bb32a0055013789400000000600000473218000012cc8600aa28009b9c
noncomputable def c1597tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cb32ca8000b1ccb2a0aaac732ca8aaab1ccb2a0aaab332ca82aaa9bc72a2aaaa6f1ca8000acccb2a2aaab332ca8
noncomputable def c1597tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 711924904) c1597tlll c1597tllr
noncomputable def c1597tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000281aaaa006b2e005501378d4555404de352aaaeb32ca8aaab2ccb2a0002eb32ca82aabaccb2a0aaa801acb8
noncomputable def c1597tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x55557666b25555013764501557666b255570000d250001990ca040005e39915000199664555550137ab1
noncomputable def c1597tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1597tlrl c1597tlrr
noncomputable def c1597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733041863848) c1597tll c1597tlr
noncomputable def c1597trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15555e39955015576665555555d99955015578e65540550359ac9555578e6b240556659ac955559966b255550359ac9
noncomputable def c1597trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c73250eaaaa0000e08002800050e000accc94395550000ae955559966554055035995555540d66554aa28000382
noncomputable def c1597trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22924335445) c1597trll c1597trlr
noncomputable def c1597trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaaac732566aaaa9bc5598aaab332566aaaaccc959aaaaa6ec566000bacc943aaaa800975e2aaa9bb1598aaaa6f1566
noncomputable def c1597trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x554e000120eaaa801a566514e000120eaaaeb325662aab2cc959aaaacb325662aabacc9598aaa801a566
noncomputable def c1597trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932060923238) c1597trrl c1597trrr
noncomputable def c1597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749937934) c1597trl c1597trr
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22915816137) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0xd0359ccb378e6ecc8137d6652cca39933324de29bb00048000), (unpackWindows 7 3 5 0x15554aaaaaaa015455140028000), c1597t⟩
theorem c1597tlll_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tlll.values = true := by
  decide +kernel
theorem c1597tllr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tllr.values = true := by
  decide +kernel
theorem c1597tll_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 711924904) c1597tlll c1597tllr (by decide +kernel) c1597tlll_closed c1597tllr_closed
theorem c1597tlrl_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tlrl.values = true := by
  decide +kernel
theorem c1597tlrr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tlrr.values = true := by
  decide +kernel
theorem c1597tlr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1597tlrl c1597tlrr (by decide +kernel) c1597tlrl_closed c1597tlrr_closed
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733041863848) c1597tll c1597tlr (by decide +kernel) c1597tll_closed c1597tlr_closed
theorem c1597trll_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597trll.values = true := by
  decide +kernel
theorem c1597trlr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597trlr.values = true := by
  decide +kernel
theorem c1597trl_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22924335445) c1597trll c1597trlr (by decide +kernel) c1597trll_closed c1597trlr_closed
theorem c1597trrl_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597trrl.values = true := by
  decide +kernel
theorem c1597trrr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597trrr.values = true := by
  decide +kernel
theorem c1597trr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932060923238) c1597trrl c1597trrr (by decide +kernel) c1597trrl_closed c1597trrr_closed
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749937934) c1597trl c1597trr (by decide +kernel) c1597trl_closed c1597trr_closed
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22915816137) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 1032709537
noncomputable def c1598tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3cfc0ff33fc3fc3ff000c03f0cfc0cfc
noncomputable def c1598tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3700dc3343cdcfc4ff103c70f10fc7ff1
noncomputable def c1598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1598tll c1598tlr
noncomputable def c1598trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3bf32303830e0ccb332ff34c32f0c8f32
noncomputable def c1598trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff33f3bfcefc38ccef33bc33
noncomputable def c1598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1598trl c1598trr
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1598t⟩
theorem c1598tll_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tll.values = true := by
  decide +kernel
theorem c1598tlr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tlr.values = true := by
  decide +kernel
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1598tll c1598tlr (by decide +kernel) c1598tll_closed c1598tlr_closed
theorem c1598trl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598trl.values = true := by
  decide +kernel
theorem c1598trr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598trr.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1598trl c1598trr (by decide +kernel) c1598trl_closed c1598trr_closed
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 1032717537
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x41232810001778ca0405500002812a8a0026670002a66faa80000000ca0405501337940001765de5000032ef18000000000600000560918000018bbc6000004317794
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2e2ecbab000b5862eac0003eb0483000b8bbd4394538000483000acbb2eac002800050e000b5825438055431763d0154fac30940555d9763d2a8a0000e08002b2ef50e
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81745941) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2b0c4317bb2f37d4099beb0c5decbbd337e2ec65d958240048000), (unpackWindows 4 3 5 0x15455140028000), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81745941) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 1032733537
noncomputable def c1600tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fcffc0c3c03f33f000c0c300fc0ff0
noncomputable def c1600tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ffcf3f03fccff3ffc
noncomputable def c1600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1600tll c1600tlr
noncomputable def c1600trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff703dcfc4ff1ffc40fd
noncomputable def c1600trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff38ccefff4c32303bcce
noncomputable def c1600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1600trl c1600trr
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1600t⟩
theorem c1600tll_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tll.values = true := by
  decide +kernel
theorem c1600tlr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tlr.values = true := by
  decide +kernel
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1600tll c1600tlr (by decide +kernel) c1600tll_closed c1600tlr_closed
theorem c1600trl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600trl.values = true := by
  decide +kernel
theorem c1600trr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600trr.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1600trl c1600trr (by decide +kernel) c1600trl_closed c1600trr_closed
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 1032741537
noncomputable def c1601tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc33f3cfc0ff0ff000c03f0cfc3ff0
noncomputable def c1601tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7c31fff303130c40f1
noncomputable def c1601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1601tll c1601tlr
noncomputable def c1601trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fdc0f4c3df0f4cfd
noncomputable def c1601trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff38cce30cbc32303bcce
noncomputable def c1601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1601trl c1601trr
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1601t⟩
theorem c1601tll_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tll.values = true := by
  decide +kernel
theorem c1601tlr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tlr.values = true := by
  decide +kernel
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1601tll c1601tlr (by decide +kernel) c1601tll_closed c1601tlr_closed
theorem c1601trl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601trl.values = true := by
  decide +kernel
theorem c1601trr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601trr.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1601trl c1601trr (by decide +kernel) c1601trl_closed c1601trr_closed
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 1032749537
noncomputable def c1602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f103c70f1fff33fc3ff3031f3f3ff033f33f000c03f03fc03fc
noncomputable def c1602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333f3bfce3338c32303bcce3ff43fdcff703d3fc7ff1c3f7ffd
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1602t⟩
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tl.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tr.values = true := by
  decide +kernel
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 1032773537
noncomputable def c1603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c703103c4ffc0ff33fcfff0cfc3fc3ff00fc003033c3cf0cfc3cfc
noncomputable def c1603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338ffd0ff73fdc0f73f13fc7ff1c3f7ffd
noncomputable def c1603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1603tl c1603tr
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1603t⟩
theorem c1603tl_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tl.values = true := by
  decide +kernel
theorem c1603tr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tr.values = true := by
  decide +kernel
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1603tl c1603tr (by decide +kernel) c1603tl_closed c1603tr_closed
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 1032781537
noncomputable def c1604tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f0ff000c03f0cfc3ff0
noncomputable def c1604tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c40f13ff3ffcc0c70f1
noncomputable def c1604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1604tll c1604tlr
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce303bc0ef33bffdcff4ffdc3f4ff1ffc703d0ff4c32
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1604t⟩
theorem c1604tll_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tll.values = true := by
  decide +kernel
theorem c1604tlr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tlr.values = true := by
  decide +kernel
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1604tll c1604tlr (by decide +kernel) c1604tll_closed c1604tlr_closed
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 1032797537
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf103fc4cffc30ff00ffc300c430fccc3f03ff0000c00ff0cffc003fc
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcf33f33c0cc33f303fcc300e0cf38cffd30ff40ffdcc0c83fce
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 1032653557
noncomputable def c1606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333038ccecf3700d0f34c320fc40f1c3c4cfc00c00fcc0c73f1
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1606t⟩
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  decide +kernel
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 1032661557
noncomputable def c1607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef0cf3cd03343cd30c80f1c3c403100c0cfcc0c400d
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1607t⟩
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  decide +kernel
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 1032669557
noncomputable def c1608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff100373f1c3c43f13fc7cfcc0c70fc00c00fc33f00f1
noncomputable def c1608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cccce033b0cef33803230c8fcd0f373cdff34c0e
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1608t⟩
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  decide +kernel
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 1032693557
noncomputable def c1609tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2daaeaa82aa36abaaa0aa8baaeaa88aa299baaa0002baaeaa88aa2eabaaa22a8800999c000a99baaa0aa2800999c000000006000003aae1802aa20026670aa8a66eaa8
noncomputable def c1609tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15154dd58b9015557562e551501338b900015755c555160000b25015537562e400055c3281015404cdc5405500002812aa2005aac22a88016ab00000000ca040004dd5715
noncomputable def c1609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381788670632) c1609tll c1609tlr
noncomputable def c1609trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaa280003828aa20000e0951502d574554555755d1405502d5745545400023640554dd574554553755d14055013374501540b562e551502d58b9545404cdd1405555d5745
noncomputable def c1609trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x14538000483544e000120caa880165562aa36ab955a2a8daae5568aa2005955a2a8a66e5562aa2eab955a2a8800964e000aeab9438002daae50e2aa299b955a2a8baae556
noncomputable def c1609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1609trl c1609trr
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448836159673) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xb02d5abab3754099daae755c99b80048000), (unpackWindows 7 3 5 0x11544aa8aa2a015455140028000), c1609t⟩
theorem c1609tll_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tll.values = true := by
  decide +kernel
theorem c1609tlr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tlr.values = true := by
  decide +kernel
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381788670632) c1609tll c1609tlr (by decide +kernel) c1609tll_closed c1609tlr_closed
theorem c1609trl_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609trl.values = true := by
  decide +kernel
theorem c1609trr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609trr.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1609trl c1609trr (by decide +kernel) c1609trl_closed c1609trr_closed
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448836159673) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 1032709557
noncomputable def c1610tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ffcc0c40f10ff33fc00c0cfcf3f0ffc
noncomputable def c1610tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f3700dcfc4ff1ffc70cd
noncomputable def c1610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1610tll c1610tlr
noncomputable def c1610trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303830ecc38f32f0c8332cccbf32
noncomputable def c1610trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcffce333bcce3f3bc33
noncomputable def c1610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1610trl c1610trr
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1610t⟩
theorem c1610tll_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tll.values = true := by
  decide +kernel
theorem c1610tlr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tlr.values = true := by
  decide +kernel
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1610tll c1610tlr (by decide +kernel) c1610tll_closed c1610tlr_closed
theorem c1610trl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610trl.values = true := by
  decide +kernel
theorem c1610trr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610trr.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1610trl c1610trr (by decide +kernel) c1610trl_closed c1610trr_closed
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 1032717557
noncomputable def c1611tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15899c2d540564e16b5500010abca040005aaf281015404ce054aa2800999c01540000a0400042d5794000000006000004e1579400016b55e500000003281
noncomputable def c1611tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c2d6ab3000b6b5aacd4538000483000a99c2aac002ce16ab3000b38558f8002c2d563e01596b5ad54aa28000382000a0001438002dad563e
noncomputable def c1611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23155534677) c1611tl c1611tr
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d6b42d69c2d6b5616ace15026699c00048000), (unpackWindows 4 3 5 0x15455140028000), c1611t⟩
theorem c1611tl_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611tl.values = true := by
  decide +kernel
theorem c1611tr_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611tr.values = true := by
  decide +kernel
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23155534677) c1611tl c1611tr (by decide +kernel) c1611tl_closed c1611tr_closed
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 1032733557
noncomputable def c1612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf3fd30c8c0e03c70f100c0cfcc0c43fd
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1612t⟩
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  decide +kernel
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 1032741557
noncomputable def c1613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c70f1f0f703100c0cfcf3f3c31
noncomputable def c1613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc32303bffd0ff73fd3ff4c32
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1613t⟩
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tl.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tr.values = true := by
  decide +kernel
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 1032749557
noncomputable def c1614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333bc33cff4c32303b0f1c0f703100c0cfc03c43fd
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1614t⟩
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  decide +kernel
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 1032773557
noncomputable def c1615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c703103c4ffc0ff33fcfff0cfc3fc3ff00fc003033c3cf0cfc3cfc
noncomputable def c1615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338ffd0ff73fdc0f73f13fc7ff1c3f7ffd
noncomputable def c1615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1615tl c1615tr
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1615t⟩
theorem c1615tl_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tl.values = true := by
  decide +kernel
theorem c1615tr_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tr.values = true := by
  decide +kernel
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1615tl c1615tr (by decide +kernel) c1615tl_closed c1615tr_closed
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 1032781557
noncomputable def c1616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff1c0f73f1f3c43f13fc40f1c3c7cfc00c0cfcc0c4cf1
noncomputable def c1616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc33333bcce3f38c323038ffd0ff73fdfff7c0e
noncomputable def c1616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1616tl c1616tr
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1616t⟩
theorem c1616tl_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616tl.values = true := by
  decide +kernel
theorem c1616tr_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616tr.values = true := by
  decide +kernel
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1616tl c1616tr (by decide +kernel) c1616tl_closed c1616tr_closed
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 1032797557
noncomputable def c1617tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfff0cffc0fff330fc000c00ff00c3f00ffc
noncomputable def c1617tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff7c0fd00ff73ff1003c40ff10ffc4c0fd
noncomputable def c1617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1617tll c1617tlr
noncomputable def c1617trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3833ce3cf3b303203ff4cffdf3ff4300e
noncomputable def c1617trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffcc3ff3cffccf3f33c0cc33f3ccfcc0ff3
noncomputable def c1617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c1617trl c1617trr
noncomputable def c1617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c1617tl c1617tr
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3300), c1617t⟩
theorem c1617tll_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tll.values = true := by
  decide +kernel
theorem c1617tlr_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tlr.values = true := by
  decide +kernel
theorem c1617tl_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1617tll c1617tlr (by decide +kernel) c1617tll_closed c1617tlr_closed
theorem c1617trl_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617trl.values = true := by
  decide +kernel
theorem c1617trr_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617trr.values = true := by
  decide +kernel
theorem c1617tr_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c1617trl c1617trr (by decide +kernel) c1617trl_closed c1617trr_closed
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c1617tl c1617tr (by decide +kernel) c1617tl_closed c1617tr_closed
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 1032661577
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cef0ccc0e0334c320f380f1c3c403100c0cfcc0c400d
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 1032669577
noncomputable def c1619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cef0ccc0e30c800e0f380f1c3c403100c0cfcc0c40cd
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1619t⟩
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  decide +kernel
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 1032693577
noncomputable def c1620tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf1cf3c7c0f1003c4c0f1033c430fccc3f0c330000c00330f0cc0c031
noncomputable def c1620tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3ce3c0cc03ce3cc3bf30e30f38300ecc03b00cdff3c400cdcc0c8330e
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1620t⟩
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620tl.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620tr.values = true := by
  decide +kernel
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 1032733577
noncomputable def c1621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f1c3c4cfc00c0c3030f3031
noncomputable def c1621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3cecf380cec3f4c32303b0ce
noncomputable def c1621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1621tl c1621tr
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1621t⟩
theorem c1621tl_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tl.values = true := by
  decide +kernel
theorem c1621tr_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tr.values = true := by
  decide +kernel
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1621tl c1621tr (by decide +kernel) c1621tl_closed c1621tr_closed
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 1032741577
noncomputable def c1622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f130f703100c0cfcf3f3c31
noncomputable def c1622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff383ce30cbc32303b3ce
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1622t⟩
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tl.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tr.values = true := by
  decide +kernel
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 1032749577
noncomputable def c1623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cef0ccc3230383ce03c70f100c0cfcc0c40fd
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1623t⟩
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  decide +kernel
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 1032781577
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1f3c43f1cfc40f1c3c7cfc00c0cfcc0c4cf1
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc330f3b3ce3f3bc0e3338c3203f70fd303bcce
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 15112645597
noncomputable def c1625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcc0ef0cc3ff03c70f100c0cfcc0c4c32
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1625t⟩
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  decide +kernel
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 18952645597
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcfff0fccff0ffcc0ec3c4c32c0c403033f3cfc03c7c33
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 1096653537
noncomputable def c1627tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c1627tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c43fcc0f00fcc3f33fc
noncomputable def c1627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c1627tll c1627tlr
noncomputable def c1627trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3337ccd0f3700dcfc4ff1ffc70cd
noncomputable def c1627trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff38cceff34c32303bcce
noncomputable def c1627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1627trl c1627trr
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1627t⟩
theorem c1627tll_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tll.values = true := by
  decide +kernel
theorem c1627tlr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tlr.values = true := by
  decide +kernel
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c1627tll c1627tlr (by decide +kernel) c1627tll_closed c1627tlr_closed
theorem c1627trl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627trl.values = true := by
  decide +kernel
theorem c1627trr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627trr.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1627trl c1627trr (by decide +kernel) c1627trl_closed c1627trr_closed
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 1096653597
noncomputable def c1628tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff33fcc0c40fc00c003cc0f30fc
noncomputable def c1628tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd3337ff10fc73f13fc700d
noncomputable def c1628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1628tll c1628tlr
noncomputable def c1628trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fce333bcce3f38c32cf34fcdff34c0e
noncomputable def c1628trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf303cf0f333cc3f3
noncomputable def c1628tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1628trl c1628trr
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1628t⟩
theorem c1628tll_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tll.values = true := by
  decide +kernel
theorem c1628tlr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tlr.values = true := by
  decide +kernel
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1628tll c1628tlr (by decide +kernel) c1628tll_closed c1628tlr_closed
theorem c1628trl_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628trl.values = true := by
  decide +kernel
theorem c1628trr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628trr.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1628trl c1628trr (by decide +kernel) c1628trl_closed c1628trr_closed
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 21576677217
noncomputable def c1629tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c1629tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc700dc3373f103c70f10fc4ff1
noncomputable def c1629tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1629tll c1629tlr
noncomputable def c1629trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce3038ccef33bfcd0f373cd3f34c32
noncomputable def c1629trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f00cfc3300fc0ff
noncomputable def c1629tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1629trl c1629trr
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1629t⟩
theorem c1629tll_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tll.values = true := by
  decide +kernel
theorem c1629tlr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tlr.values = true := by
  decide +kernel
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1629tll c1629tlr (by decide +kernel) c1629tll_closed c1629tlr_closed
theorem c1629trl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629trl.values = true := by
  decide +kernel
theorem c1629trr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629trr.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1629trl c1629trr (by decide +kernel) c1629trl_closed c1629trr_closed
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 1096693237
noncomputable def c1630tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaa9a006b2a005501367542aabacc32a2aaaeb30ca82a9a006b2a0aaac330ca8aaab0cc32a00550136714000000006000004330180000b0cc32a0002eb30ca8
noncomputable def c1630tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14d50000d2501540d660d4aa28009b1d2aaa0026c76aaa8009b1d0000000ca0400066032812a9c0026762aa700099d801540000a040006619815
noncomputable def c1630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465927296852) c1630tll c1630tlr
noncomputable def c1630trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaaaa0000e08002800050e555598661555550000ae92a8a0000e080550359ac155540d66b040556619ac1015404cdae555501336b955559866b040556619855
noncomputable def c1630trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14538000483554e000120eaaaeb305662aaa006959aaaa801a5662aab0cc159aaaac330566000bacc1438aa6800954eaa9a0025538aaaeb30566
noncomputable def c1630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741541134) c1630trl c1630trr
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465929537589) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x681ace619d6610cc00048000), (unpackWindows 9 3 5 0x55552aab5534aa6aaaa015455140028000), c1630t⟩
theorem c1630tll_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630tll.values = true := by
  decide +kernel
theorem c1630tlr_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630tlr.values = true := by
  decide +kernel
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465927296852) c1630tll c1630tlr (by decide +kernel) c1630tll_closed c1630tlr_closed
theorem c1630trl_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630trl.values = true := by
  decide +kernel
theorem c1630trr_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630trr.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741541134) c1630trl c1630trr (by decide +kernel) c1630trl_closed c1630trr_closed
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465929537589) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 1096693257
noncomputable def c1631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccccd30c8c0ec0c40f100c030ccc330f1
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1631t⟩
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  decide +kernel
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 1096693297
noncomputable def c1632tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x54d404d9d30aa6801acf02aa7acc32a26a9eb30ca8015404d9d30aa9c330ca89aa70cc32a00550136714000000006000004330180000b0cc32a0002eb30ca8
noncomputable def c1632tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15350359835015404d5ae66a98009b1d53780003494055035983500019866054aa28009b1d01540000a0400000032810001980ca04aa98009b1d
noncomputable def c1632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656034729200) c1632tll c1632tlr
noncomputable def c1632trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb0cc1438002eb3050e2a8a0000e0a6a98000382000a0001438055661984d54d5986613405503599c10155986670553566199c154d40d6670553500009e9
noncomputable def c1632trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa70009adb9a9c0026b6e6a9801a566514e000120d53380004832aa7acc159a6a9eb305669a9a0027958aa9c3305669aa70cc1598aa9801a566
noncomputable def c1632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731889311318) c1632trl c1632trr
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457337358009) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x681ace619d6610cc00048000), (unpackWindows 9 3 5 0x4d532aa73534aa6aa6a015455140028000), c1632t⟩
theorem c1632tll_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tll.values = true := by
  decide +kernel
theorem c1632tlr_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tlr.values = true := by
  decide +kernel
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656034729200) c1632tll c1632tlr (by decide +kernel) c1632tll_closed c1632tlr_closed
theorem c1632trl_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632trl.values = true := by
  decide +kernel
theorem c1632trr_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632trr.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731889311318) c1632trl c1632trr (by decide +kernel) c1632trl_closed c1632trr_closed
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457337358009) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 1096693357
noncomputable def c1633tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04002d6b676401540000a0405556b674c0000000060000059d0180015404d9c50002a6b6764
noncomputable def c1633tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aa75ad6cd4aa9a6b5b3501729ad6cd4002d6ceca900015b3a054aa28009b1d000a9b3b2a405c8135b35
noncomputable def c1633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60830337) c1633tll c1633tlr
noncomputable def c1633trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aa75ad9ae8aa9a6b66ba01729ad9ae8002d9d050e01555b3a704aa28000382000a000143805c81366ba
noncomputable def c1633trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2e5b5ad6b6cb96a6b5adb54db5ad6b6cb968135adb514e000120cb968009adb54da04d6b6d536a6b5adb
noncomputable def c1633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24921204410) c1633trl c1633trr
noncomputable def c1633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24921201461) c1633tl c1633tr
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b5b26b6026d5ad535a8135b3a15b380048000), (unpackWindows 6 3 5 0x5c9553015455140028000), c1633t⟩
theorem c1633tll_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tll.values = true := by
  decide +kernel
theorem c1633tlr_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tlr.values = true := by
  decide +kernel
theorem c1633tl_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60830337) c1633tll c1633tlr (by decide +kernel) c1633tll_closed c1633tlr_closed
theorem c1633trl_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633trl.values = true := by
  decide +kernel
theorem c1633trr_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633trr.values = true := by
  decide +kernel
theorem c1633tr_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24921204410) c1633trl c1633trr (by decide +kernel) c1633trl_closed c1633trr_closed
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24921201461) c1633tl c1633tr (by decide +kernel) c1633tl_closed c1633tr_closed
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 1096693377
noncomputable def c1634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3340ccd033c4ccf10c334c031003c4030c000c0033030c30c0f1
noncomputable def c1634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccccf3330cc3b330e3c0cf3c320c0380c32cf33730320f0cb300e
noncomputable def c1634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1634tl c1634tr
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1634t⟩
theorem c1634tl_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tl.values = true := by
  decide +kernel
theorem c1634tr_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tr.values = true := by
  decide +kernel
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1634tl c1634tr (by decide +kernel) c1634tl_closed c1634tr_closed
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 1096693437
noncomputable def c1635tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaaabacc32a0002eb30ca82aabacc32a0aaac330ca8aaaaccc32a0002c330ca8aaab0cc32a0002b330ca82aaa99b32a2aaaa66cca8015404d9e5000000001800000ccc06000004330180000a99b32a0aaab330ca8
noncomputable def c1635tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15404cd8f55550000d25555404ceac4aaa8009b1d00019866054aa28009b1daaaa0026c74000660328101540000a0400000032812a9e0026762aaa801aca8015404d9f5155501367d4aa9e00267600004d99815
noncomputable def c1635tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732963122344) c1635tll c1635tlr
noncomputable def c1635trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa0001438aa28000382aaaa0000e09555035985555559866154055035985555540002ba55554d9985555540d66b040554d9985555559866b040554d99ac155553666b040556619ac101540d66b040556619855
noncomputable def c1635trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15538000483aaaa00695994538000483aaabacc159aaaac3305662aabacc1598aaa801a566aaaaccc159aaaaa66c5662aaaccc159aaaa800954e000b0cc1438002eb3050e2aaa99b1598aaac330566
noncomputable def c1635tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724763918) c1635trl c1635trr
noncomputable def c1635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465927284285) c1635tl c1635tr
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x681ace6199b3204cf5984330666099b00048000), (unpackWindows 7 3 5 0x15554aaaaaaa015455140028000), c1635t⟩
theorem c1635tll_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tll.values = true := by
  decide +kernel
theorem c1635tlr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tlr.values = true := by
  decide +kernel
theorem c1635tl_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732963122344) c1635tll c1635tlr (by decide +kernel) c1635tll_closed c1635tlr_closed
theorem c1635trl_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635trl.values = true := by
  decide +kernel
theorem c1635trr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635trr.values = true := by
  decide +kernel
theorem c1635tr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724763918) c1635trl c1635trr (by decide +kernel) c1635trl_closed c1635trr_closed
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465927284285) c1635tl c1635tr (by decide +kernel) c1635tl_closed c1635tr_closed
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 1096693457
noncomputable def c1636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc0ef03bccdf3c4ccd30cb0f1c0c40f13cf00300cf333cfcf0cf1
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1636t⟩
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  decide +kernel
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 1096693497
noncomputable def c1637tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9aa7acc32a0002eb30ca82aa7acc32a0aa9c330ca89aa6ccc32a0002c330ca89aa70cc32a0002b330ca82aa69ab32a26a9a6acca8015404d9e5000000001800000ccc06000004330180000a9ab32a0aa9b330ca8
noncomputable def c1637tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1555666704055013563d54d404d58f553e0000d252aa60026c766a98009b1d54d404d66c400066198150001980ca04000559981501540000a0553501367cc2aa6006b3c26a9801acf00000000ca04aa28009b1d
noncomputable def c1637tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22818285516) c1637tll c1637tlr
noncomputable def c1637trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb0cc1438002800050e000accc1438aa2800038254d40d6613553500009e99aa60000e09535661984d54d55666134055661984d54d40d6670405566199c154d5986670405503599c101555666134055035984d
noncomputable def c1637trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x26a78009adb54ce000120caa78009adb9aa6006959a6a9eb305662aa6006959945380004839aa70cc159a6a9b3305662aa70cc159a6a9a6ac5669aa60027958aa9a6ac5662aa6ccc1598aa9eb30566
noncomputable def c1637tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 783484174) c1637trl c1637trr
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457425848769) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x681ace619ab3204d7598433066609ab00048000), (unpackWindows 7 3 5 0x1354caa9aa6a015455140028000), c1637t⟩
theorem c1637tll_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tll.values = true := by
  decide +kernel
theorem c1637tlr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tlr.values = true := by
  decide +kernel
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22818285516) c1637tll c1637tlr (by decide +kernel) c1637tll_closed c1637tlr_closed
theorem c1637trl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637trl.values = true := by
  decide +kernel
theorem c1637trr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637trr.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 783484174) c1637trl c1637trr (by decide +kernel) c1637trl_closed c1637trr_closed
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457425848769) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 1096693557
noncomputable def c1638tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf1cf3c4c0f1f03c40cf1f0cf0c031000c0033c30cf000f1
noncomputable def c1638tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc330e3cc3bf30ecc0c8300eff3c430cdcc337300e
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1638t⟩
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tl.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tr.values = true := by
  decide +kernel
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 1096701217
noncomputable def c1639tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x118c9854000464c615015404c9854000498c2810000000060005500002810000000ca04000464c281
noncomputable def c1639tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa98c9954002ca3193d000b19464f4002a63193d2a8a0026474002a64caa9016a04c64f4002c63193d
noncomputable def c1639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77800981) c1639tll c1639tlr
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15f194632c057c6318cb015f28c632c05781318cb015f28ca2ccb5780098cb015e98c632c057a6328b3000b28c9ec94538000483000a98c9ec8002800050e000b1931ec805a81327b2000b18c9ec8057c6328b3
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529858) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x946518c931901328ca328c6318a631026319300048000), (unpackWindows 5 3 5 0xb5015455140028000), c1639t⟩
theorem c1639tll_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tll.values = true := by
  decide +kernel
theorem c1639tlr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tlr.values = true := by
  decide +kernel
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77800981) c1639tll c1639tlr (by decide +kernel) c1639tll_closed c1639tlr_closed
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529858) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 1096709217
noncomputable def c1640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc0e0c3b30ec3c4ccd00c303103c4c32
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1640t⟩
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  decide +kernel
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 2376717217
noncomputable def c1641tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc303f0333c00cf0c33c3ccf0303c000f0c03c3cc30000c3c030f0cc3c0f0
noncomputable def c1641tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf1f33c7f0f1f03c4f0f1033c7c331003c7cc31f00c4cc3130cc4c0f1
noncomputable def c1641tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1641tlll c1641tllr
noncomputable def c1641tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00df0034cff1fcfc40ff1f3fc433f1ccfc4c3f1ff3c403f1f0fc4f3f1
noncomputable def c1641tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccdf3337f0cdcc334f0cd03334c0cdf0337c30df3034c30d0033430cd
noncomputable def c1641tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c1641tlrl c1641tlrr
noncomputable def c1641tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1641tll c1641tlr
noncomputable def c1641trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0383c0e0c03b30f2cf3cb300ecf0cb33cdcc0cbfccdcf334fccd0cf373332
noncomputable def c1641trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcce0cf3b3ccefc3383cce3f33830cecc33b330eff038330efcc38f0ce
noncomputable def c1641trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211982) c1641trll c1641trlr
noncomputable def c1641trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf333fcccc3333ff0cc0333ccccc3c33cf0ccf0330c0cf3033fc0ccfc33
noncomputable def c1641trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0ff3c3ff30fccc3cf30f03c3cc30ff0c3cfc0f3f3ccf00f00c3c330f
noncomputable def c1641trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c1641trrl c1641trrr
noncomputable def c1641tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1641trl c1641trr
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 7 3 2 0x3f3f30fc300), c1641t⟩
theorem c1641tlll_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tlll.values = true := by
  decide +kernel
theorem c1641tllr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tllr.values = true := by
  decide +kernel
theorem c1641tll_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1641tlll c1641tllr (by decide +kernel) c1641tlll_closed c1641tllr_closed
theorem c1641tlrl_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tlrl.values = true := by
  decide +kernel
theorem c1641tlrr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tlrr.values = true := by
  decide +kernel
theorem c1641tlr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c1641tlrl c1641tlrr (by decide +kernel) c1641tlrl_closed c1641tlrr_closed
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1641tll c1641tlr (by decide +kernel) c1641tll_closed c1641tlr_closed
theorem c1641trll_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641trll.values = true := by
  decide +kernel
theorem c1641trlr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641trlr.values = true := by
  decide +kernel
theorem c1641trl_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211982) c1641trll c1641trlr (by decide +kernel) c1641trll_closed c1641trlr_closed
theorem c1641trrl_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641trrl.values = true := by
  decide +kernel
theorem c1641trrr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641trrr.values = true := by
  decide +kernel
theorem c1641trr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c1641trrl c1641trrr (by decide +kernel) c1641trrl_closed c1641trrr_closed
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1641trl c1641trr (by decide +kernel) c1641trl_closed c1641trr_closed
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1642M : Machine 4 := unpackMachine4 15176717217
noncomputable def c1642tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1765d854000000328100017624a067a780098d000000000600aa780098d02e9e00263400550000281
noncomputable def c1642tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd4f40c5e6c753d5d979b101740c5e6c75350000c252a8a0026874ba98009a1d9ea6002687405d5d979b1
noncomputable def c1642tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75068949) c1642tlll c1642tllr
noncomputable def c1642tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xacbb349a7a98000382000a000143b53d01319f1d4f51e5d93753d00009e12a8a0000e0b53d031764dd4f5765d93405d031764dd4f404c78f753d47979b1015404c78f405d0131e3d0175765d93405d479764d
noncomputable def c1642tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25039567281) c1642tll c1642tlr
noncomputable def c1642trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9ea7cbb357a7a9e2ecd5e2ea7cbb357a7a9b2ecd5e000bcbb349a7a980095462ea6cbb3578ba9e2ecd5e
noncomputable def c1642trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15404d1e5c00032ec4830001cbb120d45380004839ea60063578ba9a63cd5e9ea698f357b5338000483
noncomputable def c1642trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 801414155614) c1642trll c1642trlr
noncomputable def c1642trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9ea698f2fac002a63cbeb2ea698f2facba9f2ecbeb9ea78bb2fac002f2ecbeb9ea7cbb2fac002e2ecbeb2ea6cbb2fae7a9b2ecbebd4f404d1f3e7a98018bab000a98f2eac05d01347cf000acbb2facba9e2ecbeb
noncomputable def c1642tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 801414155179) c1642trl c1642trr
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 774819110) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x98f000c4797062f765c098f2ecc5d8cbb00048000), (unpackWindows 8 3 5 0xd4f402ea7a99753015455140028000), c1642t⟩
theorem c1642tlll_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tlll.values = true := by
  decide +kernel
theorem c1642tllr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tllr.values = true := by
  decide +kernel
theorem c1642tll_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75068949) c1642tlll c1642tllr (by decide +kernel) c1642tlll_closed c1642tllr_closed
theorem c1642tlr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tlr.values = true := by
  decide +kernel
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25039567281) c1642tll c1642tlr (by decide +kernel) c1642tll_closed c1642tlr_closed
theorem c1642trll_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trll.values = true := by
  decide +kernel
theorem c1642trlr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trlr.values = true := by
  decide +kernel
theorem c1642trl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 801414155614) c1642trll c1642trlr (by decide +kernel) c1642trll_closed c1642trlr_closed
theorem c1642trr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trr.values = true := by
  decide +kernel
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 801414155179) c1642trl c1642trr (by decide +kernel) c1642trl_closed c1642trr_closed
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 774819110) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 1096733537
noncomputable def c1643tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc0c3cf0f33f000c0c300fc0ff0
noncomputable def c1643tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff303103c73fc33f3cfc0ff0ffc
noncomputable def c1643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1643tll c1643tlr
noncomputable def c1643trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f703dcfc4ff1ffc40fd
noncomputable def c1643trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f338fceff38c0e3ff7ffd30c8cce
noncomputable def c1643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1643trl c1643trr
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1643t⟩
theorem c1643tll_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tll.values = true := by
  decide +kernel
theorem c1643tlr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tlr.values = true := by
  decide +kernel
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1643tll c1643tlr (by decide +kernel) c1643tll_closed c1643tlr_closed
theorem c1643trl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643trl.values = true := by
  decide +kernel
theorem c1643trr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643trr.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1643trl c1643trr (by decide +kernel) c1643trl_closed c1643trr_closed
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 1096773237
noncomputable def c1644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc33c3c4cfd30cb3ccc0c40cc00c000c0f300f1
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1644t⟩
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  decide +kernel
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 1096773257
noncomputable def c1645tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff0ffc03f000c0cf0f3c33f0
noncomputable def c1645tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f13f33fccc0c70f1
noncomputable def c1645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1645tll c1645tlr
noncomputable def c1645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338ffd0ff73fd33f703d03f70fdf3f7ffd
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1645t⟩
theorem c1645tll_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tll.values = true := by
  decide +kernel
theorem c1645tlr_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tlr.values = true := by
  decide +kernel
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1645tll c1645tlr (by decide +kernel) c1645tll_closed c1645tlr_closed
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tr.values = true := by
  decide +kernel
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 1096773277
noncomputable def c1646tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1646tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f13f33fccc0c70f1
noncomputable def c1646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1646tll c1646tlr
noncomputable def c1646trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb3fd3ff7ffd33f7cfdc0f40fdc3f43fd
noncomputable def c1646trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33cf38fceff3bcce033b0ce33383ce
noncomputable def c1646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1646trl c1646trr
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1646t⟩
theorem c1646tll_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tll.values = true := by
  decide +kernel
theorem c1646tlr_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tlr.values = true := by
  decide +kernel
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1646tll c1646tlr (by decide +kernel) c1646tll_closed c1646tlr_closed
theorem c1646trl_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646trl.values = true := by
  decide +kernel
theorem c1646trr_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646trr.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1646trl c1646trr (by decide +kernel) c1646trl_closed c1646trr_closed
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 1096773337
noncomputable def c1647tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc03cf0cf3c003f0cfcc030f0000c00f300fcc330f0
noncomputable def c1647tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc400f1033c4c3f100f30c3cc03fc03ff0cffc0c031
noncomputable def c1647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1647tll c1647tlr
noncomputable def c1647trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff4ccfd00ff4c3fd0c3f730fd300f4cf3d303f40cfd
noncomputable def c1647trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cf33ce0ff3b3fcecc33b3ccecc0c8300e0fc3833ce
noncomputable def c1647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1647trl c1647trr
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1647t⟩
theorem c1647tll_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tll.values = true := by
  decide +kernel
theorem c1647tlr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tlr.values = true := by
  decide +kernel
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1647tll c1647tlr (by decide +kernel) c1647tll_closed c1647tlr_closed
theorem c1647trl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647trl.values = true := by
  decide +kernel
theorem c1647trr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647trr.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1647trl c1647trr (by decide +kernel) c1647trl_closed c1647trr_closed
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 1096773377
noncomputable def c1648tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff33ff00f333cc0fc33f000c0cf0f3c0ff0
noncomputable def c1648tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f703dc3f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c1648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1648tll c1648tlr
noncomputable def c1648trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc38f32fcc8c0e30c8332cff4ffdfff7332
noncomputable def c1648trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff33f3bfcefc38ccef33bc33
noncomputable def c1648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1648trl c1648trr
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1648t⟩
theorem c1648tll_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tll.values = true := by
  decide +kernel
theorem c1648tlr_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tlr.values = true := by
  decide +kernel
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1648tll c1648tlr (by decide +kernel) c1648tll_closed c1648tlr_closed
theorem c1648trl_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648trl.values = true := by
  decide +kernel
theorem c1648trr_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648trr.values = true := by
  decide +kernel
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1648trl c1648trr (by decide +kernel) c1648trl_closed c1648trr_closed
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 1096773397
noncomputable def c1649tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc033f0ccfc00ff00f3c33cf0000c030f0cc3c003f0
noncomputable def c1649tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf40ff133fc4c03d003c40cf100f30c3cc300c4c3f1
noncomputable def c1649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1649tll c1649tlr
noncomputable def c1649trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0380ffd33ff73032333f403fd0c3f730fd033f4c3fd
noncomputable def c1649trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcccf03303ccc3f33ccf383fcecc33b3cce0cf3b3fce
noncomputable def c1649tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c1649trl c1649trr
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1649t⟩
theorem c1649tll_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tll.values = true := by
  decide +kernel
theorem c1649tlr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tlr.values = true := by
  decide +kernel
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1649tll c1649tlr (by decide +kernel) c1649tll_closed c1649tlr_closed
theorem c1649trl_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649trl.values = true := by
  decide +kernel
theorem c1649trr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649trr.values = true := by
  decide +kernel
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c1649trl c1649trr (by decide +kernel) c1649trl_closed c1649trr_closed
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 1096773437
noncomputable def c1650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccff0cfc00c3c30f0f3cfc
noncomputable def c1650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc323038cfdc0c40f1c3c7cfd
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1650t⟩
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tl.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tr.values = true := by
  decide +kernel
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 1096773457
noncomputable def c1651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccfd30c8c0ec0c40f100c03fccff30f1
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1651t⟩
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  decide +kernel
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 1096773477
noncomputable def c1652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc70f10fc70313ff3ffc03c43fc3fc3ff00fc003033c3cf0cfc33fc
noncomputable def c1652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338ffd0ff73fd33f7ff1c0f70fdf3f7ffd
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1652t⟩
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tl.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tr.values = true := by
  decide +kernel
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 1096773537
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc70f10fc70313ff3ffc03c43fc3fc3ff00fc003033c3cf0cfc33fc
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338ffd0ff73fd33f7ff1c0f70fdf3f7ffd
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 1096773557
noncomputable def c1654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc70f10fc70313ff3ffc03c43fc3fc3ff00fc003033c3cf0cfc33fc
noncomputable def c1654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338ffd0ff73fd33f7ff1c0f70fdf3f7ffd
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1654t⟩
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tl.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tr.values = true := by
  decide +kernel
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 1096773597
noncomputable def c1655tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c0fd30ff0c031003c43ff0cffc333f0000c033f003fc003fc
noncomputable def c1655tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff30ff38f03303fcf30320c0380ffdcc3f4c3fd33ff433ce
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1655t⟩
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tl.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tr.values = true := by
  decide +kernel
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 1096781217
noncomputable def c1656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f7ff1cfc4ff1c0f4cf1f3c40f100c3031c3c43f1
noncomputable def c1656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc33333bcce3f38c323038ffd0ff73fdfff7c0e
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1656t⟩
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tl.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tr.values = true := by
  decide +kernel
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 8776797217
noncomputable def c1657tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc40cf130fc40ff1cfcc0c031000c00f300fcc000f1
noncomputable def c1657tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff403fd30ff40ffdcc3f40cfd33cf4c0fd0c3f4ccfd
noncomputable def c1657tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1657tll c1657tlr
noncomputable def c1657trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc3fcecff38f033cf33833ce0c0383f0ecc33b33ce
noncomputable def c1657trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3c3ff3cffcc03cf0cfcf33f30f3cf3cf300fcc0ff3
noncomputable def c1657tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c1657trl c1657trr
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1657t⟩
theorem c1657tll_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tll.values = true := by
  decide +kernel
theorem c1657tlr_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tlr.values = true := by
  decide +kernel
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1657tll c1657tlr (by decide +kernel) c1657tll_closed c1657tlr_closed
theorem c1657trl_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657trl.values = true := by
  decide +kernel
theorem c1657trr_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657trr.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c1657trl c1657trr (by decide +kernel) c1657trl_closed c1657trr_closed
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 21576797217
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff40ffd303f430fdcc3f4c031003c43ff0000c00ff0cffc00ff1
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc3ff03fcc3ff3cffccf0330cfcc33cecc0c8300e0ff3b33f3
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 1160693217
noncomputable def c1659tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c00d003c4c0f1033c43330cccc33030000c0303000cc0c031
noncomputable def c1659tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330ce3c0cc330eccc3830cecc0c8300e303340ccd33337300e
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1659t⟩
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659tl.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659tr.values = true := by
  decide +kernel
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 15240717217
noncomputable def c1660tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a98006b5940004631f55000ba8c7d554590000d2501540000a040000003281000118c7cf407eea318f8001fa8c63e000aea318f8002b18c63e000000001802dfa006a3a0007c6318f801fb18c63e005a83518f8
noncomputable def c1660tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16e0d6bb9caa2801accb000ba8fab7c003c63eea7000118f9e5c000463ea9f01540d6b2cd45380004832a8a0026478002eb59baa000a000143805b8351f752a8a0000e0800047c938201540d65858000463e483
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013129077) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x118f81ad001a06a3a8c63188000), (unpackWindows 6 3 5 0x5b80aa000e55140028000), c1660t⟩
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660tl.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660tr.values = true := by
  decide +kernel
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013129077) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 1160733537
noncomputable def c1661tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fcffc0c3c03f33f000c0c300fc0ff0
noncomputable def c1661tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ffcf3f03fccff3ffc
noncomputable def c1661tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1661tll c1661tlr
noncomputable def c1661trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff703dcfc4ff1ffc40fd
noncomputable def c1661trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff38ccefff4c32303bcce
noncomputable def c1661tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1661trl c1661trr
noncomputable def c1661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1661tl c1661tr
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1661t⟩
theorem c1661tll_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tll.values = true := by
  decide +kernel
theorem c1661tlr_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tlr.values = true := by
  decide +kernel
theorem c1661tl_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1661tll c1661tlr (by decide +kernel) c1661tll_closed c1661tlr_closed
theorem c1661trl_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661trl.values = true := by
  decide +kernel
theorem c1661trr_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661trr.values = true := by
  decide +kernel
theorem c1661tr_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1661trl c1661trr (by decide +kernel) c1661trl_closed c1661trr_closed
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1661tl c1661tr (by decide +kernel) c1661tl_closed c1661tr_closed
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 1160773217
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c03dcffc0c031003c733f003fc330f0000c030f00cfc03ff0
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce3c0cc30cecc33833ce33ff7303200ff4c3fd03ff4300e
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 2504645297
noncomputable def c1663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e00cc0f1c3c4c3203303cc00c000cc033031
noncomputable def c1663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cf333c3cfcfccff303cf0f30fcc00f
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1663t⟩
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tl.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tr.values = true := by
  decide +kernel
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 3784693217
noncomputable def c1664tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c00d003c4c0f1033c43330cccc33030000c0303000cc0c031
noncomputable def c1664tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33c330eccc38f033cc0c8300e303340ccd33337300e
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1664t⟩
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tl.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tr.values = true := by
  decide +kernel
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 3784773217
noncomputable def c1665tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c03dcffc0c031003c733f003fc330f0000c030f00cfc03ff0
noncomputable def c1665tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33c33ce0ff38f03333ff7303200ff4c3fd03ff4300e
noncomputable def c1665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1665tl c1665tr
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1665t⟩
theorem c1665tl_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tl.values = true := by
  decide +kernel
theorem c1665tr_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tr.values = true := by
  decide +kernel
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1665tl c1665tr (by decide +kernel) c1665tl_closed c1665tr_closed
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 8904645257
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc32303bc33c0c40f100c030ccc330f1
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 8904645277
noncomputable def c1667tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c33000c00c33030c30cc3c330000c00330c0cc0000c
noncomputable def c1667tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf1033c70cf1333c4c0f1300c400f1c03c7c0f1
noncomputable def c1667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c1667tll c1667tlr
noncomputable def c1667trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3b00f20c03b300e000cb3032cf3c4fcf1ff3c400f2
noncomputable def c1667trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cf0033f00cf0c33cf0333cc3bf30e0c0cc300f
noncomputable def c1667tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c1667trl c1667trr
noncomputable def c1667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1667tl c1667tr
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1667t⟩
theorem c1667tll_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667tll.values = true := by
  decide +kernel
theorem c1667tlr_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667tlr.values = true := by
  decide +kernel
theorem c1667tl_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c1667tll c1667tlr (by decide +kernel) c1667tll_closed c1667tlr_closed
theorem c1667trl_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667trl.values = true := by
  decide +kernel
theorem c1667trr_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667trr.values = true := by
  decide +kernel
theorem c1667tr_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c1667trl c1667trr (by decide +kernel) c1667trl_closed c1667trr_closed
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1667tl c1667tr (by decide +kernel) c1667tl_closed c1667tr_closed
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 8904645377
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c83c32033c4ccf1cc0c8c031003c4030c000c0033030c30c0f1
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33f3ccf0c33f30cf0333cf0330cccc330e0c03b300eccc38f333
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 8904645457
noncomputable def c1669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333cc0ef3c4c32f03b0f1c0c40f13cf00300cf333cfcf0cf1
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1669t⟩
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  decide +kernel
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 8904645477
noncomputable def c1670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3cc0c433c00c0c3cf0f333c
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cfc0f333fcf230cbc3233c8c0e
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1670t⟩
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tl.values = true := by
  decide +kernel
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 8904645557
noncomputable def c1671tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf1cf3c4c0f1f03c40cf1f0cf0c031000c0033c30cf000f1
noncomputable def c1671tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33ff30e3c0cc30cfcc038330eff3c730320c038f30e
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1671t⟩
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 2) c1671tl.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 2) c1671tr.values = true := by
  decide +kernel
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 2) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 10184653217
noncomputable def c1672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf333bc3330c830dcc34c0ecfc70f10fc703100c00f003c700d
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1672t⟩
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  decide +kernel
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 10184773217
noncomputable def c1673tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300f403f103fc4c0310ffc33ff0003c733f0cf3c033f0033c000300c3c330f00f3c00ff0
noncomputable def c1673tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33cf0330c33c33ce0c3383cce0ff3b303203ff4cffd00ff4c33d303f4ccfd30ff4300e
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c1673t⟩
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tl.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tr.values = true := by
  decide +kernel
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 11464645217
noncomputable def c1674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c30ecc3bc33c3c4c3200c303103c4c0e
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1674t⟩
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  decide +kernel
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 21704645237
noncomputable def c1675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccffc3c4c32303b3ccc0c40cc00c000c0f300f1
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1675t⟩
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  decide +kernel
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 21704645497
noncomputable def c1676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc32303bc33c0c40f100c03fccff30f1
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1676t⟩
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  decide +kernel
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 22984693217
noncomputable def c1677tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaa780149d87a9e0052760aa7d26c9a87a9ec9b26a0002d26c9a87a9f49b26a1ea7a62c9a8000ac9b26a0002a62c9a800000000600000326c1802a9e98b26a0aa7b26c9a8
noncomputable def c1677tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5502937b153d40a4dec40554d937b10155164dec54f545937b153d5364dec40004d9361553ec000289405501316150000000ca040004d832810001164d8554f501317b1
noncomputable def c1677tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014401) c1677tll c1677tlr
noncomputable def c1677trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b26c50e000b49b1439ea7800038253d40001f44aa28000382000a00014394f54d9363d01540a4d8f54f5459363d53d404c58f4055459363d0155364d8f54f5029363d
noncomputable def c1677trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaa7800989f7a9e002627d4f380004837a9e005153945380004832a8a002627caa7d26c54e7a9f49b1538aa7b26c54e2a9e98b1539ea7a62c54e7a9ec9b1538aa7801454e
noncomputable def c1677tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2106547280710) c1677trl c1677trr
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22818264637) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xa02939b27164c098d26c64d898b00048000), (unpackWindows 7 3 5 0xf53caa7a9ea015455140028000), c1677t⟩
theorem c1677tll_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tll.values = true := by
  decide +kernel
theorem c1677tlr_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tlr.values = true := by
  decide +kernel
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014401) c1677tll c1677tlr (by decide +kernel) c1677tll_closed c1677tlr_closed
theorem c1677trl_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677trl.values = true := by
  decide +kernel
theorem c1677trr_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677trr.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2106547280710) c1677trl c1677trr (by decide +kernel) c1677trl_closed c1677trr_closed
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22818264637) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 22984773217
noncomputable def c1678tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4c031003c40ff103fc03ff0000c033f0ccfc33ff0
noncomputable def c1678tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3fc3fce3c0cc30ffcc0c8300e30ff40ffd33ff433ce
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1678t⟩
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tl.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tr.values = true := by
  decide +kernel
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 24264693217
noncomputable def c1679tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf1ff3c43cf1f03c40cf1cf3c4c031003c4c330000c00330f0cc0c0f1
noncomputable def c1679tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffcc3ffc3ce00f38c3ce3c0cc330e3cc38300ec03373032cc03bf30e
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1679t⟩
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tl.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tr.values = true := by
  decide +kernel
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 200997257
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f103330cc00c00f0c3c3031
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33038ccef338032ffc400dc034c32
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 392997257
noncomputable def c1681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03800330cbcf10034c0ec3c703103c40cc00c3030c330cf1
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1681t⟩
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  decide +kernel
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 1032997257
noncomputable def c1682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c40cc00c00f0c3c30cc
noncomputable def c1682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333038ccef33b00d3fc7ff10034c32
noncomputable def c1682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1682tl c1682tr
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1682t⟩
theorem c1682tl_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682tl.values = true := by
  decide +kernel
theorem c1682tr_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682tr.values = true := by
  decide +kernel
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1682tl c1682tr (by decide +kernel) c1682tl_closed c1682tr_closed
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 393037257
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3000dc3034c331300c4cc31003c4c0cc333300c30000c030300f0c0c3cc
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc3030f038c0033300f3332cc3cb30320033700cdcf0c8300e
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 457037257
noncomputable def c1684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4ccc00c00ccc330031
noncomputable def c1684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00fc32003700d30c8c0e
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1684t⟩
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tl.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tr.values = true := by
  decide +kernel
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 521037257
noncomputable def c1685tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003400f100fc4000d303300031000c000f000330c031
noncomputable def c1685tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30030c33800033000c000e000c83032cc0c8300e
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1685t⟩
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tl.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tr.values = true := by
  decide +kernel
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 1033037257
noncomputable def c1686tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcc00330c0cc333300cf0000c000f00c3c03cf0
noncomputable def c1686tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c0dc0034c00d0303403f1330c4cf31003c4000d
noncomputable def c1686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1686tll c1686tlr
noncomputable def c1686trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ecf0cb3f32ccfcb03cdc3c34cf0d00f373032
noncomputable def c1686trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf33330cc3c3303cccc0330c3383cce000cc3033
noncomputable def c1686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1686trl c1686trr
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c1686t⟩
theorem c1686tll_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tll.values = true := by
  decide +kernel
theorem c1686tlr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tlr.values = true := by
  decide +kernel
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1686tll c1686tlr (by decide +kernel) c1686tll_closed c1686tlr_closed
theorem c1686trl_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686trl.values = true := by
  decide +kernel
theorem c1686trr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686trr.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1686trl c1686trr (by decide +kernel) c1686trl_closed c1686trr_closed
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 1097037257
noncomputable def c1687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf033303800d30cbc0e33c40f1c3c70cc00c00ccc0c7cf1
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1687t⟩
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  decide +kernel
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 1161037257
noncomputable def c1688tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c031330c4c3313333003cc000c003f030330c3cc
noncomputable def c1688tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ccdc0334c0cd03337030dc00370c0d00c3400cd
noncomputable def c1688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1688tll c1688tlr
noncomputable def c1688trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf2cc3c80cf20f3c800f2cc0cb3c32cccc830f2
noncomputable def c1688trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333330cc033330cccc0330f0380cce0cf380c33
noncomputable def c1688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1688trl c1688trr
noncomputable def c1688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1688tl c1688tr
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c1688t⟩
theorem c1688tll_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tll.values = true := by
  decide +kernel
theorem c1688tlr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tlr.values = true := by
  decide +kernel
theorem c1688tl_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1688tll c1688tlr (by decide +kernel) c1688tll_closed c1688tlr_closed
theorem c1688trl_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688trl.values = true := by
  decide +kernel
theorem c1688trr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688trr.values = true := by
  decide +kernel
theorem c1688tr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1688trl c1688trr (by decide +kernel) c1688trl_closed c1688trr_closed
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1688tl c1688tr (by decide +kernel) c1688tl_closed c1688tr_closed
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 393117257
noncomputable def c1689tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x2b2107667a874642107667a87484210bb97a8742b210bb97a87464210bb97a874015907667a87400005002eecb08769d002eecd0000ac0000781400000000001800000076668180ed3b400007814000acbb97a874
noncomputable def c1689tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x2b3b4002ee5e5843b4002ee5e5000acbbb33ea1643b400017eb9843b400017eb90000005dd99950159000000b9d0000000003281000ac00000281ed3b40000028100000ccd03281a769000000b9d
noncomputable def c1689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2324438287100020) c1689tll c1689tlr
noncomputable def c1689trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x2b21d002eea2e8421d002eea2e000050000060e0158500000382a768500000382000057666860e84210bbb33ee9643b405dd99f52b210bbb33ee96421005dcbee98421005dcbee964210bbb33ee9843b405dd99f5
noncomputable def c1689trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x6421dbbb33d538421dbbb33d536421d05dcbd538421d05dcbd532b21dbbb33d53000ac00017743ed3b4000177438769d00000a5e6421d05dd9a4e8421d05dd9a4e00000bbb334030159d05dcbd53
noncomputable def c1689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23764152457806) c1689trl c1689trr
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23708317826793) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x5dd900017bbb33002ee05dcb7666800000), (unpackWindows 15 4 5 0x8769d8421d6421d2b21d0159ded3b4843b4643b484210642102b21001590000ac0000500000), c1689t⟩
theorem c1689tll_closed : every (GhostNGram.checkLocal c1689M c1689S 3) c1689tll.values = true := by
  decide +kernel
theorem c1689tlr_closed : every (GhostNGram.checkLocal c1689M c1689S 3) c1689tlr.values = true := by
  decide +kernel
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 3) c1689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2324438287100020) c1689tll c1689tlr (by decide +kernel) c1689tll_closed c1689tlr_closed
theorem c1689trl_closed : every (GhostNGram.checkLocal c1689M c1689S 3) c1689trl.values = true := by
  decide +kernel
theorem c1689trr_closed : every (GhostNGram.checkLocal c1689M c1689S 3) c1689trr.values = true := by
  decide +kernel
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 3) c1689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23764152457806) c1689trl c1689trr (by decide +kernel) c1689trl_closed c1689trr_closed
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 3) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23708317826793) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 457117257
noncomputable def c1690tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33313f330310cc43cc00c00ccc3333cc
noncomputable def c1690tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f433dccf403d03c70f1cfc703d
noncomputable def c1690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1690tll c1690tlr
noncomputable def c1690trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ef3c8ff2ffc8f320ff73fd30c8cf2
noncomputable def c1690trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0c33338fce030ccc3
noncomputable def c1690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1690trl c1690trr
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1690t⟩
theorem c1690tll_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tll.values = true := by
  decide +kernel
theorem c1690tlr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tlr.values = true := by
  decide +kernel
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1690tll c1690tlr (by decide +kernel) c1690tll_closed c1690tlr_closed
theorem c1690trl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trl.values = true := by
  decide +kernel
theorem c1690trr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trr.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1690trl c1690trr (by decide +kernel) c1690trl_closed c1690trr_closed
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 521117257
noncomputable def c1691tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcccc300c4c0cc033330ccc333c03cf0000c00cf0c33c33cf0
noncomputable def c1691tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f103fc703f130fc433f1c33c4ccf1c03c4c0f1033c403f1
noncomputable def c1691tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1691tlll c1691tllr
noncomputable def c1691tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3d33cf4c33df0cf40f3df00f4033d33fc7003d300f7033d
noncomputable def c1691tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ccb303200ccb0332c0ff4c3fd303f4ccfd00ff4cffd
noncomputable def c1691tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249661) c1691tlrl c1691tlrr
noncomputable def c1691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c1691tll c1691tlr
noncomputable def c1691trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3030e30c38300ecc038030e33cc83f32cccc80f32c3ccb3f32
noncomputable def c1691trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33830cecc338f0ce33c383f0eccc380f0ec3c3b3f0e
noncomputable def c1691trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1691trll c1691trlr
noncomputable def c1691trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3c330c30c3cc30cf0c30ff3b3fce3f33833ceccf38c0c3
noncomputable def c1691trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0f0fc333f0c3fc30cf0f33c30f30f3cc33f30c0fc3
noncomputable def c1691trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52419) c1691trrl c1691trrr
noncomputable def c1691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c1691trl c1691trr
noncomputable def c1691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1691tl c1691tr
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c1691t⟩
theorem c1691tlll_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tlll.values = true := by
  decide +kernel
theorem c1691tllr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tllr.values = true := by
  decide +kernel
theorem c1691tll_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1691tlll c1691tllr (by decide +kernel) c1691tlll_closed c1691tllr_closed
theorem c1691tlrl_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tlrl.values = true := by
  decide +kernel
theorem c1691tlrr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tlrr.values = true := by
  decide +kernel
theorem c1691tlr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249661) c1691tlrl c1691tlrr (by decide +kernel) c1691tlrl_closed c1691tlrr_closed
theorem c1691tl_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c1691tll c1691tlr (by decide +kernel) c1691tll_closed c1691tlr_closed
theorem c1691trll_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trll.values = true := by
  decide +kernel
theorem c1691trlr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trlr.values = true := by
  decide +kernel
theorem c1691trl_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1691trll c1691trlr (by decide +kernel) c1691trll_closed c1691trlr_closed
theorem c1691trrl_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trrl.values = true := by
  decide +kernel
theorem c1691trrr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trrr.values = true := by
  decide +kernel
theorem c1691trr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52419) c1691trrl c1691trrr (by decide +kernel) c1691trrl_closed c1691trrr_closed
theorem c1691tr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c1691trl c1691trr (by decide +kernel) c1691trl_closed c1691trr_closed
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1691tl c1691tr (by decide +kernel) c1691tl_closed c1691tr_closed
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 1033117257
noncomputable def c1692tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd00ff400f103fc7003d303300fcc000c033f003fc0c031
noncomputable def c1692tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc0f30cfcc0ff30c03833ce03ff4cffdcc0c83fce
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1692t⟩
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692tl.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692tr.values = true := by
  decide +kernel
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 1161117257
noncomputable def c1693tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff40ffdc00f4c0fd00ff4c031003c4c0cc000c00ff003f300ff1
noncomputable def c1693tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc3fce303cc33f30c03833cecc0c833f203fc80fce
noncomputable def c1693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1693tl c1693tr
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1693t⟩
theorem c1693tl_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tl.values = true := by
  decide +kernel
theorem c1693tr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tr.values = true := by
  decide +kernel
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1693tl c1693tr (by decide +kernel) c1693tl_closed c1693tr_closed
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 3848973297
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c40cc00c00f0c3c30cc
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3038ccef3380323fc7ff1c034c32
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 3849013297
noncomputable def c1695tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa858012ba08a16004ae80002caeeba02a232bbae82288caeeba0000aebbae80a88baeeba0000000006000003aee1800150001d852288baeeba0
noncomputable def c1695tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5400f95b1445003e56c50b4000091d0150095dcb5114025772d0000000ca040005dc32812a18001f3422860007cd001500000a040005dd7715
noncomputable def c1695tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1173599843908) c1695tll c1695tlr
noncomputable def c1695trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800040e000aebb9038a8280003828a220000e090ca00003820151775dd151145dd77454451775e2e405402578b94450095e2e511400008c9
noncomputable def c1695trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a18000287ca8580074668a16001d198a860000a1f8a232bb9178a88801245e2a22ebb917a288baee45e2a232bb917a288801245e
noncomputable def c1695tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749659150) c1695trl c1695trr
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22646978745) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x95eeeb801295dcebb80038000), (unpackWindows 10 3 5 0x228895118a185432285950b445002a00028000), c1695t⟩
theorem c1695tll_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tll.values = true := by
  decide +kernel
theorem c1695tlr_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tlr.values = true := by
  decide +kernel
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1173599843908) c1695tll c1695tlr (by decide +kernel) c1695tll_closed c1695tlr_closed
theorem c1695trl_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695trl.values = true := by
  decide +kernel
theorem c1695trr_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695trr.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749659150) c1695trl c1695trr (by decide +kernel) c1695trl_closed c1695trr_closed
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22646978745) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 5512965297
noncomputable def c1696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00f303bcf130cbc0ec3c703103c40cc00c3030c330cf1
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1696t⟩
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  decide +kernel
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 7688965297
noncomputable def c1697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e003cc3233c7cf1303b03103c40cc00c3030c3330f1
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1697t⟩
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  decide +kernel
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 10248973297
noncomputable def c1698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc70f1c0c40f10fc7cf003330f000c00f033c30cc
noncomputable def c1698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33800f30c8c0e333bfcd00cb3cdc0343cd3f37032
noncomputable def c1698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1698tl c1698tr
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1698t⟩
theorem c1698tl_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tl.values = true := by
  decide +kernel
theorem c1698tr_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tr.values = true := by
  decide +kernel
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1698tl c1698tr (by decide +kernel) c1698tl_closed c1698tr_closed
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 10249013297
noncomputable def c1699tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303303cf0cf3c030f00fcc33f30cc3c3333000cc033300f0c000300c0c33030cf0c00f30
noncomputable def c1699tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x334c30d33c34c00d333c4c3f133034c0f133cc400f1330c4c3cc33f30c03130cc40cf1
noncomputable def c1699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52428) c1699tll c1699tlr
noncomputable def c1699trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03b3cf2ccfcb3f32cccc8cf32cc3cb3c32cc0c8cc3230f340ccd3333403cd300c8c332
noncomputable def c1699trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303cfc033f0ccfc0c3f000fc303f0f0fcc3383f0ecfc38330e0f03b3c0eccc3b3cce
noncomputable def c1699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c1699trl c1699trr
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1699t⟩
theorem c1699tll_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tll.values = true := by
  decide +kernel
theorem c1699tlr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tlr.values = true := by
  decide +kernel
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52428) c1699tll c1699tlr (by decide +kernel) c1699tll_closed c1699tlr_closed
theorem c1699trl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699trl.values = true := by
  decide +kernel
theorem c1699trr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699trr.values = true := by
  decide +kernel
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c1699trl c1699trr (by decide +kernel) c1699trl_closed c1699trr_closed
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 10249077297
noncomputable def c1700t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc003c30cfcc0c8300e00c3800f100ff4c0cc000c030f0300c4c032
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1700t⟩
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700t.values = true := by
  decide +kernel
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 12616965297
noncomputable def c1701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cc00ff038c32303803333c40f1c3c70cc00c00ccc0c7cf1
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1701t⟩
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  decide +kernel
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 14089013297
noncomputable def c1702tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf1f03c40cf1c03c4c031003c4c0f130330c330f0cc00330000c03030c0cc3c0cc
noncomputable def c1702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003f3cc3bf30e0cc38300ecc03b330ec0337fcf1003373cf1f33c43cf13f3c73032
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1702t⟩
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tl.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tr.values = true := by
  decide +kernel
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 14089029297
noncomputable def c1703tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x32a01ea3200006a59614000a3d2ee800caaeee8c800011d2c6000540007614000000006010ca80001800001771c6000003a59614
noncomputable def c1703tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x543a3a92d0001a5ddc540542eee91d015001ea4b400038e3281032ba8ea32005400002810000000ca040006963281
noncomputable def c1703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54419237064) c1703tll c1703tlr
noncomputable def c1703trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb1d2d038002800040e000b771d0380028f4b40e00191d47554a8280003822a18000f5540065dd1d5500183d475540002eee382
noncomputable def c1703trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x64752ae72a180002a7c0065dd2ae700183d4ab9c0003a3a5b2000a3d4b288002c752ca2015001e96c80006a3a5b2
noncomputable def c1703tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769469602) c1703trl c1703trr
noncomputable def c1703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22659967277) c1703tl c1703tr
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xd474e8e803d69778ea43d4aee947511ea37745777474b1e97771c0018000), (unpackWindows 5 3 5 0x150c001802a00028000), c1703t⟩
theorem c1703tll_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tll.values = true := by
  decide +kernel
theorem c1703tlr_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tlr.values = true := by
  decide +kernel
theorem c1703tl_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54419237064) c1703tll c1703tlr (by decide +kernel) c1703tll_closed c1703tlr_closed
theorem c1703trl_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703trl.values = true := by
  decide +kernel
theorem c1703trr_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703trr.values = true := by
  decide +kernel
theorem c1703tr_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769469602) c1703trl c1703trr (by decide +kernel) c1703trl_closed c1703trr_closed
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22659967277) c1703tl c1703tr (by decide +kernel) c1703tl_closed c1703tr_closed
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 14089101297
noncomputable def c1704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf1c33303100c0c3003300f1
noncomputable def c1704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0e333bccec3f4c32ffc703d03f4c0e
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1704t⟩
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tl.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tr.values = true := by
  decide +kernel
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1705M : Machine 4 := unpackMachine4 14089109297
noncomputable def c1705tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x5c88038cf81b004200e33e06c0106cf753519145c80e33e06c0004038cf81b0014a0001d01400001365f4050a41b000003000000000000c01b50d0000030000001d4c70c0000050e33dd28
noncomputable def c1705tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x233dd4c54014a3dd4d91d005280000140400000000c5010000131c31404881b0000d48c4206c00035231b5170e33c8744208038cf81b208200e33e06c5c86c00035232081b0000d48c
noncomputable def c1705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 149671258611820) c1705tll c1705tlr
noncomputable def c1705trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x106c00e33d48881b0038cf5200015d4d97ca8014a0038cf425c86c00e33d4800003dd4c702000140000283852900000e36d41b5000038cd606d40000e33514a1400001c0800057531ca0e
noncomputable def c1705trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x41b5233dd5d3c001075365b7f2208000e36cfd08200038db3f8208000e36cfd45c80038db3f5c88000e36cfe06d400000d0f8206c00e33d4886d400000d0f14a4000006c7c04200038db3f
noncomputable def c1705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 290387037572946) c1705trl c1705trr
noncomputable def c1705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 148245091246901) c1705tl c1705tr
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x38e33dd75364f7530e33dd4c70000c0000), (unpackWindows 20 3 6 0x8208108202208004205c882081b4206c881b0106d721b6d45e06d441b5086d414a4000100052945c8000140000), c1705t⟩
theorem c1705tll_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tll.values = true := by
  decide +kernel
theorem c1705tlr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tlr.values = true := by
  decide +kernel
theorem c1705tl_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 149671258611820) c1705tll c1705tlr (by decide +kernel) c1705tll_closed c1705tlr_closed
theorem c1705trl_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705trl.values = true := by
  decide +kernel
theorem c1705trr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705trr.values = true := by
  decide +kernel
theorem c1705tr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 290387037572946) c1705trl c1705trr (by decide +kernel) c1705trl_closed c1705trr_closed
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 148245091246901) c1705tl c1705tr (by decide +kernel) c1705tl_closed c1705tr_closed
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 18312965297
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c70ccc0c700c00c303000300cc
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc003300cc0e33c7cf130cbc0e
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 20488973297
noncomputable def c1707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c40cc00c00f0c3c30cc
noncomputable def c1707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccef338c323fc7ff1c034c0e
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1707t⟩
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tl.values = true := by
  decide +kernel
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tr.values = true := by
  decide +kernel
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 23048997297
noncomputable def c1708tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfcdcc0c8c3cd03fc4c0cd03f34c0cc300c40ff0000c033f00ffc000f1
noncomputable def c1708tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff0fffc03fc03ffc0ffc33ce0ff38cff230fc80ff20c03b003f
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1708t⟩
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tl.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tr.values = true := by
  decide +kernel
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 23049013297
noncomputable def c1709tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3000cc03330cccc03c30000c03030cc0c33c30
noncomputable def c1709tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f30c0cc333303ff0cfcc033f0ccfc33ff0
noncomputable def c1709tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c1709tlll c1709tllr
noncomputable def c1709tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c4c0f1033c4cf31300c4cc3130cc400f1
noncomputable def c1709tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333400cd30334c30d33fc4c00d33034cf0d
noncomputable def c1709tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1709tlrl c1709tlrr
noncomputable def c1709tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c1709tll c1709tlr
noncomputable def c1709trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cb3332cfccb303230f340fcd33f373c32
noncomputable def c1709trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03b3ff20c03b33f2333cb3cf230fc8cff2
noncomputable def c1709trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1709trll c1709trlr
noncomputable def c1709trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3b30cecf3383f0ecf038330eccc3b3f0e
noncomputable def c1709trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fff0cffc0fff0f3fc00ff0c3fc0cff00ff
noncomputable def c1709trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c1709trrl c1709trrr
noncomputable def c1709tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1709trl c1709trr
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1709t⟩
theorem c1709tlll_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tlll.values = true := by
  decide +kernel
theorem c1709tllr_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tllr.values = true := by
  decide +kernel
theorem c1709tll_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c1709tlll c1709tllr (by decide +kernel) c1709tlll_closed c1709tllr_closed
theorem c1709tlrl_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tlrl.values = true := by
  decide +kernel
theorem c1709tlrr_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tlrr.values = true := by
  decide +kernel
theorem c1709tlr_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1709tlrl c1709tlrr (by decide +kernel) c1709tlrl_closed c1709tlrr_closed
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c1709tll c1709tlr (by decide +kernel) c1709tll_closed c1709tlr_closed
theorem c1709trll_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709trll.values = true := by
  decide +kernel
theorem c1709trlr_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709trlr.values = true := by
  decide +kernel
theorem c1709trl_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1709trll c1709trlr (by decide +kernel) c1709trll_closed c1709trlr_closed
theorem c1709trrl_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709trrl.values = true := by
  decide +kernel
theorem c1709trrr_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709trrr.values = true := by
  decide +kernel
theorem c1709trr_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c1709trrl c1709trrr (by decide +kernel) c1709trrl_closed c1709trrr_closed
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1709trl c1709trr (by decide +kernel) c1709trl_closed c1709trr_closed
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 23049053297
noncomputable def c1710tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1555002f7d5c00000edeed944000aa05fad954000aaedfad95400005002edca800005bf6edca8000000000018000000bdeed180000aa000077140000005eed944
noncomputable def c1710tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x15450000038200000eddb9895000aa05ef7ab5000aaedef7ab5000000000328100000bdda328100011002ed46400011bf6ed464000aa000002810000005db9895
noncomputable def c1710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23458028158300) c1710tll c1710tlr
noncomputable def c1710trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1555bf6fd6ea000aa05fb76ca000aaedfb76ca01555002fd6ea000aa000176ba0000005ef76ca00005bdeed50e00011002f76a200011bf6f76a200000edef76ca
noncomputable def c1710trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x2aabaedfb7edf01552bf6fdbb72aaba00017edf2aaba05fb7edf0022805fb7bb700228edfb7bb70022800017bb700012002f7bb700012bf6f7bb701552002fdbb7
noncomputable def c1710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23424751635359) c1710trl c1710trr
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21474837774) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 4 5 0xbf6fd002fdedfb705fb7bf6f7edef705ef7002f700017bf6edbdeed002ed00000), (unpackWindows 5 4 5 0x155500011000aa0000500000), c1710t⟩
theorem c1710tll_closed : every (GhostNGram.checkLocal c1710M c1710S 3) c1710tll.values = true := by
  decide +kernel
theorem c1710tlr_closed : every (GhostNGram.checkLocal c1710M c1710S 3) c1710tlr.values = true := by
  decide +kernel
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 3) c1710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23458028158300) c1710tll c1710tlr (by decide +kernel) c1710tll_closed c1710tlr_closed
theorem c1710trl_closed : every (GhostNGram.checkLocal c1710M c1710S 3) c1710trl.values = true := by
  decide +kernel
theorem c1710trr_closed : every (GhostNGram.checkLocal c1710M c1710S 3) c1710trr.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 3) c1710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23424751635359) c1710trl c1710trr (by decide +kernel) c1710trl_closed c1710trr_closed
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 3) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21474837774) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 2568997337
noncomputable def c1711t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0333730320c038c031000c033303033000f1
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1711t⟩
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711t.values = true := by
  decide +kernel
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 7688997337
noncomputable def c1712tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf31003c4cc3133f30c03130cc4c0cc333303330000c00c300fcc0c3cc
noncomputable def c1712tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0f0fcffc8300e0f03b30f2cf3cb3332cc0cb3c32cfccb33f2
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1712t⟩
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tl.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tr.values = true := by
  decide +kernel
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 8968997337
noncomputable def c1713tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4c0f1300c40c31330c4c0cc033303330000c00330cccc0cccc
noncomputable def c1713tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f030fcc038330eccc383332cccc8cccd333c40ccdcc0c8300e
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1713t⟩
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tl.values = true := by
  decide +kernel
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tr.values = true := by
  decide +kernel
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 14088997337
noncomputable def c1714t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc00ffcc0c80ccd00f34300e300c4300c3033030f0000c033300003000f1
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1714t⟩
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 2) c1714t.values = true := by
  decide +kernel
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 15368997337
noncomputable def c1715tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c730f1f00c400f1c03c4c0ccf03333330000c033303ccc0c031
noncomputable def c1715tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033f30cfc300e3c038033f0f3373ccdc3334cccdf33373032
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c1715t⟩
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tl.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tr.values = true := by
  decide +kernel
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 21768997337
noncomputable def c1716tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1003c4c0f1033c4c0cc000c03330cccc0c031
noncomputable def c1716tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cff330e00cff300e3333730320c038330e
noncomputable def c1716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1716tl c1716tr
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1716t⟩
theorem c1716tl_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716tl.values = true := by
  decide +kernel
theorem c1716tr_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716tr.values = true := by
  decide +kernel
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1716tl c1716tr (by decide +kernel) c1716tl_closed c1716tr_closed
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 23048997337
noncomputable def c1717tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c43ff03033033f0000c0333000fc00ff0
noncomputable def c1717tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c80fcd33f34cccd03fc4c0cd03334c3cd
noncomputable def c1717tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1717tll c1717tlr
noncomputable def c1717trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff38300e0cf380ff2033c8ccf230fc8cff2
noncomputable def c1717trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fff03ff03fff0cff00cff033fc03fc03ff
noncomputable def c1717tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196671) c1717trl c1717trr
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1717t⟩
theorem c1717tll_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tll.values = true := by
  decide +kernel
theorem c1717tlr_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tlr.values = true := by
  decide +kernel
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1717tll c1717tlr (by decide +kernel) c1717tll_closed c1717tlr_closed
theorem c1717trl_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717trl.values = true := by
  decide +kernel
theorem c1717trr_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717trr.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196671) c1717trl c1717trr (by decide +kernel) c1717trl_closed c1717trr_closed
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 73037337
noncomputable def c1718tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ac780f0cd8000a03c32c00041e19ac8ef747866b201dd00f0aa800000000600056000781463ec001e053bdd00f0aa8
noncomputable def c1718tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xef5803c1597bd600077c1075803c15940004335ea163ec0000a04000000328100007866457bd61e1993d
noncomputable def c1718tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085449857) c1718tll c1718tlr
noncomputable def c1718trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1de80f06567d8a0000e08002800060eeb1e0002c7bbdec335ee9077a7857ba7bde9e15ee9077b0cd7ba4ac28000382
noncomputable def c1718trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xef7b0ccb4cfbde9e0ad33077b0ccb4cc00e9e0ad33003a786595bbde9e1965600010cc900c1de9e0ad33
noncomputable def c1718tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4114177001046) c1718trl c1718trr
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3923861225) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c3203c00038000), (unpackWindows 9 3 5 0x77bd077a00758fb758fef5802b00028000), c1718t⟩
theorem c1718tll_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tll.values = true := by
  decide +kernel
theorem c1718tlr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tlr.values = true := by
  decide +kernel
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085449857) c1718tll c1718tlr (by decide +kernel) c1718tll_closed c1718tlr_closed
theorem c1718trl_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trl.values = true := by
  decide +kernel
theorem c1718trr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trr.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4114177001046) c1718trl c1718trr (by decide +kernel) c1718trl_closed c1718trr_closed
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3923861225) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 137037337
noncomputable def c1719tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1003c4c0f1033c4c0cc000c03330cccc0c031
noncomputable def c1719tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33303ccc3803030cc0f300e3333730320c038330e
noncomputable def c1719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1719tl c1719tr
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1719t⟩
theorem c1719tl_closed : every (GhostNGram.checkLocal c1719M c1719S 2) c1719tl.values = true := by
  decide +kernel
theorem c1719tr_closed : every (GhostNGram.checkLocal c1719M c1719S 2) c1719tr.values = true := by
  decide +kernel
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 2) c1719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1719tl c1719tr (by decide +kernel) c1719tl_closed c1719tr_closed
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 201037337
noncomputable def c1720tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f34c3cd03f340ccd03fc4c0cd33334c0310ffc0c0cc0cfc000300ccc003f003fc000f1
noncomputable def c1720tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f030cc0c0f030ff38300e0cf38030303fc803f230fc80cf2003c8c0f2333c8cff2
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1720t⟩
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tl.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tr.values = true := by
  decide +kernel
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 393037337
noncomputable def c1721tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc4cf3133f30c031330c4c0cc333303330000c00c300fcc0c3cc
noncomputable def c1721tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0380303ccfcb3ff20c03b3f32cc3cb3c32033373032ccccb3cf2
noncomputable def c1721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1721tl c1721tr
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1721t⟩
theorem c1721tl_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721tl.values = true := by
  decide +kernel
theorem c1721tr_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721tr.values = true := by
  decide +kernel
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1721tl c1721tr (by decide +kernel) c1721tl_closed c1721tr_closed
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 457037337
noncomputable def c1722tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303333f30003333330000c003300ccc03f30
noncomputable def c1722tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc40c31330c4003133330c3cc33f30c031
noncomputable def c1722tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c1722tlll c1722tllr
noncomputable def c1722tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f340ccd33334cf0d33034c30d30334c00d33fc4000d333c400f1303c40cf130fc40c0d
noncomputable def c1722tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1722tll c1722tlr
noncomputable def c1722trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccb33320fccb3c320c0cb30320f0c83332
noncomputable def c1722trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc383c0ecf038300ecf3cb33f2cffcb300e
noncomputable def c1722trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1722trll c1722trlr
noncomputable def c1722trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc0f33030fc0c03030f00f3c030cc0c3003cff380003cf3383f0ecfc3b30ceccf3b3003
noncomputable def c1722tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c1722trl c1722trr
noncomputable def c1722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1722tl c1722tr
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1722t⟩
theorem c1722tlll_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tlll.values = true := by
  decide +kernel
theorem c1722tllr_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tllr.values = true := by
  decide +kernel
theorem c1722tll_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c1722tlll c1722tllr (by decide +kernel) c1722tlll_closed c1722tllr_closed
theorem c1722tlr_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tlr.values = true := by
  decide +kernel
theorem c1722tl_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1722tll c1722tlr (by decide +kernel) c1722tll_closed c1722tlr_closed
theorem c1722trll_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722trll.values = true := by
  decide +kernel
theorem c1722trlr_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722trlr.values = true := by
  decide +kernel
theorem c1722trl_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1722trll c1722trlr (by decide +kernel) c1722trll_closed c1722trlr_closed
theorem c1722trr_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722trr.values = true := by
  decide +kernel
theorem c1722tr_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c1722trl c1722trr (by decide +kernel) c1722trl_closed c1722trr_closed
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1722tl c1722tr (by decide +kernel) c1722tl_closed c1722tr_closed
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 521037337
noncomputable def c1723tllll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xc47438c4a509874fa64a5000011ba424000038ea4240987438c4a503a5000718149ec8007181400000000600000040706000a280071814001438c3228
noncomputable def c1723tlllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xc520639bd6461b8647bd64cb89cdee72061b92bdbd2cadb92bdbd2c004042374ac613c38c8ac83a50c9f4c5c9ec8c9f4c5c004002374ac613cfa68ac8
noncomputable def c1723tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 13500418509392) c1723tllll c1723tlllr
noncomputable def c1723tllrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xa759edee7b8cf59edee7b800422f1d56c0ac1edee7b88359edee7b8adb865dbd6461b935dbd6461b9347bd64adb9347bd6461b865dbd64adb935dbd64
noncomputable def c1723tllrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x9ec80000a01cf5aedee7b80a280000a013a500000a010ac2edee7b8835aedee7b8835a3dee7b8a75a3dee7b8cf5a3dee7b8a75aedee7b8
noncomputable def c1723tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 739336185784) c1723tllrl c1723tllrr
noncomputable def c1723tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11937966964068) c1723tlll c1723tllr
noncomputable def c1723tlrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xcb880073a31cb304073a313a50c8e2e219ec8c8e2e21cb300073a3100006191c150a28000241d00003830a010001d210a0100035210a010a28708241d
noncomputable def c1723tlrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xcb88c9f6e990016f7382c1cb893255875cb5038c6895cb50fa66895cb306255875cb8862558756eb838c50650040012566900404125669cb313255875
noncomputable def c1723tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 13986628581937) c1723tlrll c1723tlrlr
noncomputable def c1723tlrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x61b8660b34161b9360b3410ac1345d93dadb8634b341adb9334b3419f5038cc1159f50fa6c1150ac04239ee9c520628b2f900422ecb7090ac0645d93d
noncomputable def c1723tlrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xcf592bdcb79cf58639cb7983592bdcb79a7592bdcb79cb9ef73a7598358639cb79834ef73a759a74ef73a759cf4ef73a759a758639cb79
noncomputable def c1723tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 757784094553) c1723tlrrl c1723tlrrr
noncomputable def c1723tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 738736709353) c1723tlrl c1723tlrr
noncomputable def c1723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 199169) c1723tll c1723tlr
noncomputable def c1723trlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xa75935dcb79cf5935dcb79a75865dcb79cf5865dcb79835935dcb79a759347cb79cf59347cb79a758647cb79cf58647cb798359347cb79835865dcb79
noncomputable def c1723trllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x91a2016000364220160014000140e0014007140e0014407140e28140000e0264140000e02adb92ac97a10ac22f19fa914140000e0200007080e02
noncomputable def c1723trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11928994041737) c1723trlll c1723trllr
noncomputable def c1723trlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x178ea6086613c000648e20ac708464ac4dc6195c7e00151ba6086285c6193e3a645c6193e3ac474000281e9874708281ec474708281e20ac000464a
noncomputable def c1723trlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xad9438cc51ead9438c98e6ad94625a8f6ad95325a8f6dd6438c8ed2dd64fa68ed2916438c72a2dd2c6257ab2dd2d3257ab2cb8943e90de
noncomputable def c1723trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6682013361294) c1723trlrl c1723trlrr
noncomputable def c1723trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10476498987038) c1723trll c1723trlr
noncomputable def c1723trrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xa759668dd96cf59668dd96a759a50dd96cf59a50dd968359668dd96dd6438cbb82dd64fa6bb820ac3050dd3ead9438cc576ad94fa6c5768359a50dd96
noncomputable def c1723trrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x834dedeadcea74dedeadcecf4dcdeadcecb9dcdeadce0b05edeadce0b05cdeadce834dcdeadce216d345e3b2613c645a9c6613d345a9c6a74dcdeadce
noncomputable def c1723trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 2296839005106) c1723trrll c1723trrlr
noncomputable def c1723trrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xcf4eedeadcecb9eedeadce0b06edeadce834eedeadcea74eedeadcea74e3deadcecf4e3deadcecb9dedeadce0b063deadce834e3deadcecb9e3deadce
noncomputable def c1723trrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xad952acd18bad95334a153613c660a153613d360a15300162ec84c3ad952acd1330014012342b0014412342bc4dc6287cbbad94634a153
noncomputable def c1723trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 210636803) c1723trrrl c1723trrrr
noncomputable def c1723trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 14245850688974) c1723trrl c1723trrr
noncomputable def c1723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11928460510494) c1723trl c1723trr
noncomputable def c1723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9025979140985) c1723tl c1723tr
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 37 2 7 0x22f18bb38ea4d80660bb7a3de7b79cde4d7465d4d1c6474d146454af51ba18e533418d12ac18a0fa64c94625108c023327c6191048012323838c1c20407001c000), (unpackWindows 25 2 7 0x2b6e61bb2e7ad972e2cf5a9d6835b3d3a74e0d3613f2ccc5202c1c4de7b20ac311d9874e94004028a0014000), c1723t⟩
theorem c1723tllll_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tllll.values = true := by
  decide +kernel
theorem c1723tlllr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlllr.values = true := by
  decide +kernel
theorem c1723tlll_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 13500418509392) c1723tllll c1723tlllr (by decide +kernel) c1723tllll_closed c1723tlllr_closed
theorem c1723tllrl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tllrl.values = true := by
  decide +kernel
theorem c1723tllrr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tllrr.values = true := by
  decide +kernel
theorem c1723tllr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 739336185784) c1723tllrl c1723tllrr (by decide +kernel) c1723tllrl_closed c1723tllrr_closed
theorem c1723tll_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11937966964068) c1723tlll c1723tllr (by decide +kernel) c1723tlll_closed c1723tllr_closed
theorem c1723tlrll_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlrll.values = true := by
  decide +kernel
theorem c1723tlrlr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlrlr.values = true := by
  decide +kernel
theorem c1723tlrl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 13986628581937) c1723tlrll c1723tlrlr (by decide +kernel) c1723tlrll_closed c1723tlrlr_closed
theorem c1723tlrrl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlrrl.values = true := by
  decide +kernel
theorem c1723tlrrr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlrrr.values = true := by
  decide +kernel
theorem c1723tlrr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 757784094553) c1723tlrrl c1723tlrrr (by decide +kernel) c1723tlrrl_closed c1723tlrrr_closed
theorem c1723tlr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 738736709353) c1723tlrl c1723tlrr (by decide +kernel) c1723tlrl_closed c1723tlrr_closed
theorem c1723tl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 199169) c1723tll c1723tlr (by decide +kernel) c1723tll_closed c1723tlr_closed
theorem c1723trlll_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trlll.values = true := by
  decide +kernel
theorem c1723trllr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trllr.values = true := by
  decide +kernel
theorem c1723trll_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11928994041737) c1723trlll c1723trllr (by decide +kernel) c1723trlll_closed c1723trllr_closed
theorem c1723trlrl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trlrl.values = true := by
  decide +kernel
theorem c1723trlrr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trlrr.values = true := by
  decide +kernel
theorem c1723trlr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6682013361294) c1723trlrl c1723trlrr (by decide +kernel) c1723trlrl_closed c1723trlrr_closed
theorem c1723trl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10476498987038) c1723trll c1723trlr (by decide +kernel) c1723trll_closed c1723trlr_closed
theorem c1723trrll_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trrll.values = true := by
  decide +kernel
theorem c1723trrlr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trrlr.values = true := by
  decide +kernel
theorem c1723trrl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 2296839005106) c1723trrll c1723trrlr (by decide +kernel) c1723trrll_closed c1723trrlr_closed
theorem c1723trrrl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trrrl.values = true := by
  decide +kernel
theorem c1723trrrr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trrrr.values = true := by
  decide +kernel
theorem c1723trrr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 210636803) c1723trrrl c1723trrrr (by decide +kernel) c1723trrrl_closed c1723trrrr_closed
theorem c1723trr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 14245850688974) c1723trrl c1723trrr (by decide +kernel) c1723trrl_closed c1723trrr_closed
theorem c1723tr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11928460510494) c1723trl c1723trr (by decide +kernel) c1723trl_closed c1723trr_closed
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9025979140985) c1723tl c1723tr (by decide +kernel) c1723tl_closed c1723tr_closed
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 585037337
noncomputable def c1724tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf103334c331300c4cc3133cc4cccc30f303f30000c0333030330cfcc
noncomputable def c1724tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c03030c0383c0e0000f3cf2ccfcb3f32cf0cb3332cc3cb3ff2
noncomputable def c1724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1724tl c1724tr
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1724t⟩
theorem c1724tl_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tl.values = true := by
  decide +kernel
theorem c1724tr_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tr.values = true := by
  decide +kernel
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1724tl c1724tr (by decide +kernel) c1724tl_closed c1724tr_closed
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 713037337
noncomputable def c1725t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccc300e00ccc0fcd0333403cdcc0c8c0310ffc0c0cc0f3c000300ccc030f00cfc000f1
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1725t⟩
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 2) c1725t.values = true := by
  decide +kernel
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 777037337
noncomputable def c1726tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xccd4775e0d533500076b90000000ca040001dd78154cd4775e0d66a680eebd001540000a054da0007714000000006000550007714000a03baea14da0000281
noncomputable def c1726tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x266ebc32ae799baf0cab026603b957a79980ee55e0000ebc120db428000382000a000143b33c9dd79c10012775e70533c9dd79c12a8a0000e0a6a68000a1e
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3518920423097) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3bae03b80038000), (unpackWindows 12 3 5 0xccf299e54da4f3302673537335266a015400240028000), c1726t⟩
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tl.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tr.values = true := by
  decide +kernel
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3518920423097) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 841037337
noncomputable def c1727tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc300f300fcc33f30cf0c03330000c00c300f0c33330
noncomputable def c1727tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f303ccccf33003cc0c33330cc03c30cf0c30330cccc
noncomputable def c1727tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c1727tlll c1727tllr
noncomputable def c1727tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c4c33133cc400f1cff30c031ccf30cfcc0ff30cc31
noncomputable def c1727tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd30c34cf0d00334c00d333c4c3f133fc4cc0d
noncomputable def c1727tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1727tlrl c1727tlrr
noncomputable def c1727tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1727tll c1727tlr
noncomputable def c1727trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc8fc32cccc8f332cc0c8f03233334c3cd33f373c32
noncomputable def c1727trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcb33f23cfcb3ff20f3cb3cf20c3cb30f23c3c8fcf2
noncomputable def c1727trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c1727trll c1727trlr
noncomputable def c1727trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3b3f0ecc33b3cce0cc3b330ecc0383c0ecf0383f0e
noncomputable def c1727trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f330cccf33330fccf3c330c0cf30330f0cc0333
noncomputable def c1727trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c1727trrl c1727trrr
noncomputable def c1727tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1727trl c1727trr
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1727t⟩
theorem c1727tlll_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tlll.values = true := by
  decide +kernel
theorem c1727tllr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tllr.values = true := by
  decide +kernel
theorem c1727tll_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c1727tlll c1727tllr (by decide +kernel) c1727tlll_closed c1727tllr_closed
theorem c1727tlrl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tlrl.values = true := by
  decide +kernel
theorem c1727tlrr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tlrr.values = true := by
  decide +kernel
theorem c1727tlr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1727tlrl c1727tlrr (by decide +kernel) c1727tlrl_closed c1727tlrr_closed
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1727tll c1727tlr (by decide +kernel) c1727tll_closed c1727tlr_closed
theorem c1727trll_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trll.values = true := by
  decide +kernel
theorem c1727trlr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trlr.values = true := by
  decide +kernel
theorem c1727trl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c1727trll c1727trlr (by decide +kernel) c1727trll_closed c1727trlr_closed
theorem c1727trrl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trrl.values = true := by
  decide +kernel
theorem c1727trrr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trrr.values = true := by
  decide +kernel
theorem c1727trr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c1727trrl c1727trrr (by decide +kernel) c1727trrl_closed c1727trrr_closed
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1727trl c1727trr (by decide +kernel) c1727trl_closed c1727trr_closed
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 1033037337
noncomputable def c1728tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc4c031330c4c3cc03330cccc33f3000cccfcc00cf0cccc0003000cc033300fcc0c0cc
noncomputable def c1728tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cd03334cccd33c34cc0d30c34c0cd33fc403f130fc40cf1003c4c0f1333c4c00d
noncomputable def c1728tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1728tll c1728tlr
noncomputable def c1728trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0e0cc3b330e0f038300ecc03b3c0eccfcb30f2cf3cb3332cc0cb3c32cfccb3ff2
noncomputable def c1728trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f33ccccc3f3300ccc3c33cf0cc33330c0cf33cecff383cce0c33b30cecf33b3033
noncomputable def c1728tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c1728trl c1728trr
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1728t⟩
theorem c1728tll_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tll.values = true := by
  decide +kernel
theorem c1728tlr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tlr.values = true := by
  decide +kernel
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1728tll c1728tlr (by decide +kernel) c1728tll_closed c1728tlr_closed
theorem c1728trl_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728trl.values = true := by
  decide +kernel
theorem c1728trr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728trr.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c1728trl c1728trr (by decide +kernel) c1728trl_closed c1728trr_closed
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 1097037337
noncomputable def c1729tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1003c4c0f1033c4c0cc000c03330cccc0c031
noncomputable def c1729tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33333ccc3803330cccf300e3333730320c038330e
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1729t⟩
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729tl.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729tr.values = true := by
  decide +kernel
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 1161037337
noncomputable def c1730tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c4c3cc33f30c03100fc0c0cc000c033300fcc0cccc
noncomputable def c1730tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cd303340ccd33334030d33cc400f103fc40f0d
noncomputable def c1730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1730tll c1730tlr
noncomputable def c1730trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f2cc3c80cf2cf3cb3f32cc0cb3c32cccc800f2
noncomputable def c1730trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33030cc03330cccc33ce0c0383c0e033383fce
noncomputable def c1730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1730trl c1730trr
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1730t⟩
theorem c1730tll_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tll.values = true := by
  decide +kernel
theorem c1730tlr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tlr.values = true := by
  decide +kernel
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1730tll c1730tlr (by decide +kernel) c1730tll_closed c1730tlr_closed
theorem c1730trl_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730trl.values = true := by
  decide +kernel
theorem c1730trr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730trr.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1730trl c1730trr (by decide +kernel) c1730trl_closed c1730trr_closed
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 1225037337
noncomputable def c1731t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff30c0380333033cc00f103334c0cc000c03330300c73032
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1731t⟩
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731t.values = true := by
  decide +kernel
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1732M : Machine 4 := unpackMachine4 2569077337
noncomputable def c1732t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c038ccfdcc0cb300e303c4c031003c73330000c03330303300cfd
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1732t⟩
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732t.values = true := by
  decide +kernel
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 7689077337
noncomputable def c1733tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf31003c4cc3133f30c03130cc4c0cc333303f30000c0333003030c3cc
noncomputable def c1733tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0fcffc8300e0f03b30f2cf3cb3332cc0cb3c32cfccb33f2
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1733t⟩
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tl.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tr.values = true := by
  decide +kernel
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 14089077337
noncomputable def c1734t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3fc300e0ccfc33fd003c40cfdcc0c8c0cc3c033f00c0003000300ccc0f0f00c030c031
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3300), c1734t⟩
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734t.values = true := by
  decide +kernel
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 15369077337
noncomputable def c1735tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c4c031f00c400f1fccc0c0cc000c033303ccc3c0cc
noncomputable def c1735tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfff00e0ccfcf33fff3f73032033f43cfd3f3f4300e
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1735t⟩
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tl.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tr.values = true := by
  decide +kernel
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 16649077337
noncomputable def c1736tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c4c33133cc4c03133f303fcc330c4c3cc30330cccc0fcc00030030c0333003c3033cc
noncomputable def c1736tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc3c0e0ccfcfff23cfcb3ff20c038fcf23c3cb3cf2cfccb3032cf0cb3332cc3cb33f2
noncomputable def c1736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1736tl c1736tr
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1736t⟩
theorem c1736tl_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tl.values = true := by
  decide +kernel
theorem c1736tr_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tr.values = true := by
  decide +kernel
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1736tl c1736tr (by decide +kernel) c1736tl_closed c1736tr_closed
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 20489077337
noncomputable def c1737tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c4cccc300c400f1cccc0c0cc000c003300ccc00ccc
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccfc330eccc38333fcc0c8300e333c40cfd333f7300e
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1737t⟩
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 2) c1737tl.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 2) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 2) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 21769077337
noncomputable def c1738t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f033f730320c038c031000c033303033000f1
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1738t⟩
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738t.values = true := by
  decide +kernel
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 73117337
noncomputable def c1739tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1303c40ccc33330c031cccc000cc000c003300ccc0c0cc
noncomputable def c1739tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3ccf0c330eccc3803c3cc0c8300e333c40cfd333f7300e
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1739t⟩
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tl.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tr.values = true := by
  decide +kernel
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 137117337
noncomputable def c1740t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c0cfdcc0c8300e300c400f1000c033303033000fd
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1740t⟩
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740t.values = true := by
  decide +kernel
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 201117337
noncomputable def c1741tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x35aa00f05e5d6a8001df0408a00f05e5d6a878666f40001e1999546a878666f51aa00077c1a3ec0000a0754780f0cd801580000a068fb0007814000000006000560007814000a03c32c00000003281
noncomputable def c1741tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x35ad4333d5302350ccf54d1ad4333d5346b4782f54c00043334030010782f54f5ad1e0bd5346b4786693b5ad00f0a2e0010786693b5478000b1e7d8a0000e08002800060e023403c28bb5ad1e19a4e
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739405464450) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c3203c00038000), (unpackWindows 11 3 5 0x1ad691ad011aa3edad511aa6a8f015800200028000), c1741t⟩
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tl.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tr.values = true := by
  decide +kernel
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739405464450) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 393117337
noncomputable def c1742tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f30c0cc333300f0c00c30c30c33c303f30cccc00f30cf0c00030030c03c300ccc33f30
noncomputable def c1742tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303f4cf3d003f4cc3d33fc4c03d30cf4ccf1303c40cf133cc4c031330c4c331003c4c3f1
noncomputable def c1742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c1742tll c1742tlr
noncomputable def c1742trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc383c0ecf038300eccfcb3ff2cc03b30f2ccccb3f32cc0c8ccfd30ff4cffdcf0cb3cf2
noncomputable def c1742trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc3ccf0c3fc300f0c3cc3cf30c33c30c30f33cecff3b30ce0fc3b3f0ecf33b30c3
noncomputable def c1742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c1742trl c1742trr
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1742t⟩
theorem c1742tll_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742tll.values = true := by
  decide +kernel
theorem c1742tlr_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742tlr.values = true := by
  decide +kernel
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c1742tll c1742tlr (by decide +kernel) c1742tll_closed c1742tlr_closed
theorem c1742trl_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742trl.values = true := by
  decide +kernel
theorem c1742trr_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742trr.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c1742trl c1742trr (by decide +kernel) c1742trl_closed c1742trr_closed
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 457117337
noncomputable def c1743tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4c0f1300c4033103cc4c0cc00f333330000c0333003cc00fcc
noncomputable def c1743tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f4c3fd33cf4c0fd033f4033d30cf4cff1333c4c3f1300f40f3d
noncomputable def c1743tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1743tll c1743tlr
noncomputable def c1743trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc3b30ce0cc3b330e0fc383ff20c0383cf2cc0c830f20cfcb300e
noncomputable def c1743trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0f3fc300f0c33c3ccf0c0cc30f30c30c3ccf3b3fcecc30f3cc3
noncomputable def c1743tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c1743trl c1743trr
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1743t⟩
theorem c1743tll_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tll.values = true := by
  decide +kernel
theorem c1743tlr_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tlr.values = true := by
  decide +kernel
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1743tll c1743tlr (by decide +kernel) c1743tll_closed c1743tlr_closed
theorem c1743trl_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743trl.values = true := by
  decide +kernel
theorem c1743trr_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743trr.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c1743trl c1743trr (by decide +kernel) c1743trl_closed c1743trr_closed
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 521117337
noncomputable def c1744tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x521590753848548561d07533d00000741d4c5400000000c5010000081c31404014c7532191d0053000001404000500741d308563c01d075a0014c0001d0140000000000c0000004c81c30058f680007405163da00000501
noncomputable def c1744tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xf6850000070200001d4c81c0800144c86617951451075385e5651441d4e17914c1400001c0965141d02e17985650740b85e405141d02e1795215801d02dd5685600740b7551450740b85e4051441d4e179
noncomputable def c1744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 361009181216577) c1744tll c1744tlr
noncomputable def c1744trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x8565102de5219485640b794865145102de5218001440b794860145102de5219651440b7948685684741d593965210074162e51484741d593a158f00001a1e00015320730380000219794165148401d058b8052175321666
noncomputable def c1744trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1452141d4de5b594850753796e15a11d02de5b51484740b796d65211d02de5b014850753796c000041d4c80300015321978cd65147537948601451d4de521945147537948685651d4de521805211d02de5b
noncomputable def c1744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 87865922694) c1744trl c1744trr
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21474839566) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x741d4c865075300740740b7532132070001c0000), (unpackWindows 15 3 6 0x215a15948545210148563da5215a15945945145140145000148563c014c000140000), c1744t⟩
theorem c1744tll_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tll.values = true := by
  decide +kernel
theorem c1744tlr_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tlr.values = true := by
  decide +kernel
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 361009181216577) c1744tll c1744tlr (by decide +kernel) c1744tll_closed c1744tlr_closed
theorem c1744trl_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744trl.values = true := by
  decide +kernel
theorem c1744trr_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744trr.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 87865922694) c1744trl c1744trr (by decide +kernel) c1744trl_closed c1744trr_closed
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21474839566) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 585117337
noncomputable def c1745tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1033f4c331300c4cc3133cc4cccc30f303f30000c0333030330cfcc
noncomputable def c1745tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0300f0c00030c0383c0e0300f3cf2ccfcb3f32cf0cb3332cc3cb3ff2
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1745t⟩
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tl.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tr.values = true := by
  decide +kernel
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 713117337
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c33133f303ccc30f30c0310c330030c303303330000c00c300fcc0cccc
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0e00fcf3ff2cf3cb33f20c03b3332cfccb3032003c40cfdcf0cb30f2
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 841117337
noncomputable def c1747tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37ba00f05e5dee8001df0409a00f05e5dee878666f40001e199954ee878666f53ba00077c1a3ec0000a0774780f0cd801580000a068fb0007814000000006000560007814000a03c32c00000003281
noncomputable def c1747tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37bdc333dd302770ccf74d3bdc333dd34ef6782f74c00043334830012782f74f7bd9e0bdd34ef6786693b7bd80f0a2e0012786693b7478000b1e7d8a0000e08002800060e027603c28bb7bd9e19a4e
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739405464450) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c3203c00038000), (unpackWindows 11 3 5 0x1bded3bd813ba3edbdd13ba6e8f015800240028000), c1747t⟩
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tl.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tr.values = true := by
  decide +kernel
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739405464450) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 1033117337
noncomputable def c1748tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f30cfcc3033003cc30f303f30cfcc33330000c0333003cc00ff0
noncomputable def c1748tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f40cfd300f4c33d33cf4c3f103fc40cf1003c4c0f1333c4cff1
noncomputable def c1748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1748tll c1748tlr
noncomputable def c1748trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf33833ce0fc3b3f0ecc33b300e0cc3b303230ff4cffd0c03b330e
noncomputable def c1748trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3cffcc03f30cfcf33f3cc3cc3cf30ff3b3fce0c3cf3cf3
noncomputable def c1748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1748trl c1748trr
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1748t⟩
theorem c1748tll_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tll.values = true := by
  decide +kernel
theorem c1748tlr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tlr.values = true := by
  decide +kernel
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1748tll c1748tlr (by decide +kernel) c1748tll_closed c1748tlr_closed
theorem c1748trl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748trl.values = true := by
  decide +kernel
theorem c1748trr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748trr.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1748trl c1748trr (by decide +kernel) c1748trl_closed c1748trr_closed
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 1097117337
noncomputable def c1749tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff4c0fd033f4ccfd300c400f1000c03330303300ff1
noncomputable def c1749tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff300fcc33f303fcc33ce33ff730320c0383fce
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1749t⟩
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tl.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tr.values = true := by
  decide +kernel
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 1161117337
noncomputable def c1750tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff4c3fd303f40cfd333f4c031003c40ff0000c03330303300ff1
noncomputable def c1750tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc3fce00fcc33f30c03833ce33ff7303203fc80fce
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1750t⟩
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750tl.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750tr.values = true := by
  decide +kernel
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 1225117337
noncomputable def c1751t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf30320c03803f3300c400f1000c03330303300cfd
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1751t⟩
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751t.values = true := by
  decide +kernel
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 72997357
noncomputable def c1752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f3100c70310cc43cccf300cc00c000cc330fcc
noncomputable def c1752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0cff2ffc8c0e30c8cf2c3c430dcc37cf2
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1752t⟩
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tl.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tr.values = true := by
  decide +kernel
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 200997357
noncomputable def c1753tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xdc0fc4c3f1c03c73331003c403f1300c433ccccf3300f0000c000f0303303331
noncomputable def c1753tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f03c30000c30cecc33b00030c03b30323c3c8cf0d03c370f0d000c800ce
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1753t⟩
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753tl.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753tr.values = true := by
  decide +kernel
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 584997357
noncomputable def c1754tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3730320fcc4333133cc400f1300c4cfcc0ff30cccc000c0c0cc0cf30cc31
noncomputable def c1754tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c0fc30300c3c0e0000c0f033ffc8f3f2cffc8fcf2cfcc8f0f2ccfc8300e
noncomputable def c1754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1754tl c1754tr
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1754t⟩
theorem c1754tl_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tl.values = true := by
  decide +kernel
theorem c1754tr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tr.values = true := by
  decide +kernel
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1754tl c1754tr (by decide +kernel) c1754tl_closed c1754tr_closed
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 1224997357
noncomputable def c1755t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff3cc0c8f0f20c0383331003c433cc000c0c0cc300c40f0d
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1755t⟩
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 2) c1755t.values = true := by
  decide +kernel
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 137037357
noncomputable def c1756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc373f1c0340f1ccc4f31c3c70313f300310f3003003330cccf30331
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0f003300cfce3c38cce000fff2f3c8ff23ccb0cdcf34c3233c8c0e
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1756t⟩
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tl.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 201037357
noncomputable def c1757tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0310ccc43ff03033033cc0f3c033f0000c030f0033c00ff0
noncomputable def c1757tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcd33f34cccd00f34c3cd03c34cf0d00fc40ff130034c0cd
noncomputable def c1757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1757tll c1757tlr
noncomputable def c1757trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff233fc8fcf200fc8c3f2303c8f0f2cc0c80f3233cc8ccf2
noncomputable def c1757trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c3c030cc0c0f030ff3830030c3383cce0cf380c03
noncomputable def c1757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1757trl c1757trr
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1757t⟩
theorem c1757tll_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tll.values = true := by
  decide +kernel
theorem c1757tlr_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tlr.values = true := by
  decide +kernel
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1757tll c1757tlr (by decide +kernel) c1757tll_closed c1757tlr_closed
theorem c1757trl_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757trl.values = true := by
  decide +kernel
theorem c1757trr_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757trr.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1757trl c1757trr (by decide +kernel) c1757trl_closed c1757trr_closed
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 393037357
noncomputable def c1758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc400f1330c4333133cc4cfcc0ff30cccc000c0c0cc0cf30c031
noncomputable def c1758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0380c03cffc8fff20c038fcf2ccfcb3f32cc0cb3c323c3c8f3f2
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1758t⟩
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tl.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tr.values = true := by
  decide +kernel
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 457037357
noncomputable def c1759tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3031cf30fcc00c4ccc00c00ccc3303cc
noncomputable def c1759tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30dcfc400dc0340f10cc73313cc70f1
noncomputable def c1759tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1759tll c1759tlr
noncomputable def c1759trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc8cf2f3cbc32c3373cd30c8f32
noncomputable def c1759trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f003300cfce3038f0e3338003
noncomputable def c1759tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1759trl c1759trr
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1759t⟩
theorem c1759tll_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tll.values = true := by
  decide +kernel
theorem c1759tlr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tlr.values = true := by
  decide +kernel
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1759tll c1759tlr (by decide +kernel) c1759tll_closed c1759tlr_closed
theorem c1759trl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759trl.values = true := by
  decide +kernel
theorem c1759trr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759trr.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1759trl c1759trr (by decide +kernel) c1759trl_closed c1759trr_closed
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 521037357
noncomputable def c1760tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3000310cf300fcc33f300ccc3333000cc000c000f03033003cc
noncomputable def c1760tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330340f0d003c403f1300340f3133cc40331030c4cc310ccc43f31
noncomputable def c1760tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1760tll c1760tlr
noncomputable def c1760trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c833f20c3c8f0f20f3cb3c320fccb3032000c830320f0cb3f32
noncomputable def c1760trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c3c030c3383cce0c00c000e0c03b3ff23cfc83ff23ffc83c0e
noncomputable def c1760tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1760trl c1760trr
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1760t⟩
theorem c1760tll_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tll.values = true := by
  decide +kernel
theorem c1760tlr_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tlr.values = true := by
  decide +kernel
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1760tll c1760tlr (by decide +kernel) c1760tll_closed c1760tlr_closed
theorem c1760trl_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760trl.values = true := by
  decide +kernel
theorem c1760trr_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760trr.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1760trl c1760trr (by decide +kernel) c1760trl_closed c1760trr_closed
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 585037357
noncomputable def c1761tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf103c34cf31330c433310fcc4cfcc0ff30cccc000c0c0cc0cf30c031
noncomputable def c1761tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c033ffc8300e0f03b33f23cfc8f0f2cf0cb3f323f3cb3ff2
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1761t⟩
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tl.values = true := by
  decide +kernel
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tr.values = true := by
  decide +kernel
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 713037357
noncomputable def c1762tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3331003c4c0cc0cf30c0310f3c033f0000c03f300c3c03ff0
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc300e030cc0333cc0c8f0f20333403cd03f34fcf2
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1762t⟩
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tl.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 777037357
noncomputable def c1763t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc333ffc8300e3c3c80f0dcc0c8f3f20fcc4c0310ccc433cc000c0c0cc0ff3000f1
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c1763t⟩
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763t.values = true := by
  decide +kernel
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 841037357
noncomputable def c1764tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c73cc3f30ccc00c00ccc3303cc
noncomputable def c1764tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3700d0c370f1ccc4f3103c73f1
noncomputable def c1764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1764tll c1764tlr
noncomputable def c1764trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf2f3c8f32cf34c32f0cbf32
noncomputable def c1764trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf03330ccfce3038f0e3338033
noncomputable def c1764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1764trl c1764trr
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1764t⟩
theorem c1764tll_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tll.values = true := by
  decide +kernel
theorem c1764tlr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tlr.values = true := by
  decide +kernel
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1764tll c1764tlr (by decide +kernel) c1764tll_closed c1764tlr_closed
theorem c1764trl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764trl.values = true := by
  decide +kernel
theorem c1764trr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764trr.values = true := by
  decide +kernel
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1764trl c1764trr (by decide +kernel) c1764trl_closed c1764trr_closed
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 1033037357
noncomputable def c1765tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3033cc03f30cfcc30330cccc000c000f00033003cc
noncomputable def c1765tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3303400f100fc4c00d03cc4cf31330c403310ccc43f31
noncomputable def c1765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1765tll c1765tlr
noncomputable def c1765trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc83cf23f3c833f2cfcc830f233c373032cf0c8f0f2
noncomputable def c1765trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc3cce0c0cc0c330c0383c0e0ffcb3ff23ffc830ce
noncomputable def c1765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1765trl c1765trr
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1765t⟩
theorem c1765tll_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765tll.values = true := by
  decide +kernel
theorem c1765tlr_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765tlr.values = true := by
  decide +kernel
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1765tll c1765tlr (by decide +kernel) c1765tll_closed c1765tlr_closed
theorem c1765trl_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765trl.values = true := by
  decide +kernel
theorem c1765trr_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765trr.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1765trl c1765trr (by decide +kernel) c1765trl_closed c1765trr_closed
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 1097037357
noncomputable def c1766tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc400f1330c4333133cc4cfcc0ff30cccc000c0c0cc0cf30c031
noncomputable def c1766tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0380c33cffc8fff20c038fcf2ccfcb3f32cc0cb3c323c3c8f3f2
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1766t⟩
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tl.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tr.values = true := by
  decide +kernel
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 1161037357
noncomputable def c1767tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c4cfcc0ff30c03133330c3cc000c003f03033033cc
noncomputable def c1767tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f340f0d30334cccd003c40ff10ccc4cf310fcc4030d
noncomputable def c1767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1767tll c1767tlr
noncomputable def c1767trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc8f0f2cf3c8fcf2cfcc800f2cc0cb3c32ccccb30f2
noncomputable def c1767trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc3fce030cc33330f0380ccecffc8fff20c03833ce
noncomputable def c1767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1767trl c1767trr
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1767t⟩
theorem c1767tll_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tll.values = true := by
  decide +kernel
theorem c1767tlr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlr.values = true := by
  decide +kernel
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1767tll c1767tlr (by decide +kernel) c1767tll_closed c1767tlr_closed
theorem c1767trl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trl.values = true := by
  decide +kernel
theorem c1767trr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trr.values = true := by
  decide +kernel
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1767trl c1767trr (by decide +kernel) c1767trl_closed c1767trr_closed
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 1225037357
noncomputable def c1768tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3730320fcc4333133cc400f1300c4cfcc0ff30cccc000c0c0cc0cf30cc31
noncomputable def c1768tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc0c330c0383c0e003ccf3f2cffc8fcf2cfcc8f0f2ccfc8fff2
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1768t⟩
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tl.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tr.values = true := by
  decide +kernel
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 73077357
noncomputable def c1769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33313cc4c313f330310cc4ccc0f300cc00c300cc3333cc
noncomputable def c1769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc33fcbff2303bc3233cb33dc3c433d30cbcf2
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1769t⟩
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tl.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tr.values = true := by
  decide +kernel
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 841077357
noncomputable def c1770tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c733cc3cf33f3cc0c33330cc000c0c0ccf033033cc
noncomputable def c1770tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf4033d30cf7c33dfccc400f10ccc733313ccc7c03d
noncomputable def c1770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245809) c1770tll c1770tlr
noncomputable def c1770trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc038f0323c3cbf0f23fcf7ff3df3cf43f3dcfcf73032
noncomputable def c1770trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f30cfcf33f33cfcc30f33c33bf0cecc0cf30f3
noncomputable def c1770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c1770trl c1770trr
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1770t⟩
theorem c1770tll_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770tll.values = true := by
  decide +kernel
theorem c1770tlr_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770tlr.values = true := by
  decide +kernel
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245809) c1770tll c1770tlr (by decide +kernel) c1770tll_closed c1770tlr_closed
theorem c1770trl_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770trl.values = true := by
  decide +kernel
theorem c1770trr_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770trr.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c1770trl c1770trr (by decide +kernel) c1770trl_closed c1770trr_closed
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 73117357
noncomputable def c1771tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf330cc33303cc0c3330c00c000cc0300cc
noncomputable def c1771tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f13cc40f1c3c433100c703130c7331
noncomputable def c1771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1771tll c1771tlr
noncomputable def c1771trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8f32fcc8cf2cff4c320cf733dc3f7c32
noncomputable def c1771trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3030f0c3330ccceffc8c0e3c38fce
noncomputable def c1771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1771trl c1771trr
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1771t⟩
theorem c1771tll_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tll.values = true := by
  decide +kernel
theorem c1771tlr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tlr.values = true := by
  decide +kernel
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1771tll c1771tlr (by decide +kernel) c1771tll_closed c1771tlr_closed
theorem c1771trl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771trl.values = true := by
  decide +kernel
theorem c1771trr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771trr.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1771trl c1771trr (by decide +kernel) c1771trl_closed c1771trr_closed
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 137117357
noncomputable def c1772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf403dc0f70f13cc40f1cfc43313f330310f3003003330cccf33331
noncomputable def c1772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0f0c3330cfce3c38cce030fff2f3c8ff23ccb0fdcff4c3233c8c0e
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1772t⟩
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tl.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tr.values = true := by
  decide +kernel
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 201117357
noncomputable def c1773tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33313cc4031c0c43310f333cc00c00ccc330fcc
noncomputable def c1773tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff733d03f70fd00f703dc3c43f1cfc433d
noncomputable def c1773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1773tll c1773tlr
noncomputable def c1773trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e3c3b00e303830e3fcbff23cc8cf2f3c800e
noncomputable def c1773trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c3cf38fcec338cce0f380c3
noncomputable def c1773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1773trl c1773trr
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1773t⟩
theorem c1773tll_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tll.values = true := by
  decide +kernel
theorem c1773tlr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tlr.values = true := by
  decide +kernel
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1773tll c1773tlr (by decide +kernel) c1773tll_closed c1773tlr_closed
theorem c1773trl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773trl.values = true := by
  decide +kernel
theorem c1773trr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773trr.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1773trl c1773trr (by decide +kernel) c1773trl_closed c1773trr_closed
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 393117357
noncomputable def c1774tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c40fcc300c433cccf33003ccccf300ccc33c30c0cc30c30003000cc0030c03c303ccc
noncomputable def c1774tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cf4c33d03cf4c03d30fc4cff100cf40cf1003c4c0f1cccc73c3100cc4333103cc4ccf1
noncomputable def c1774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c1774tll c1774tlr
noncomputable def c1774trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0383ff20c038fcf23c3c83cf20cfc8ff323ccc83f32cc0c8ccfd30ff4cffd0ccc830f2
noncomputable def c1774trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff0f33c30ff0f3cc30330c3cc30cf0c30c3ccf3b3fcecc33b330e0fc3b3f0ecf33b30c3
noncomputable def c1774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1774trl c1774trr
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1774t⟩
theorem c1774tll_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tll.values = true := by
  decide +kernel
theorem c1774tlr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tlr.values = true := by
  decide +kernel
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c1774tll c1774tlr (by decide +kernel) c1774tll_closed c1774tlr_closed
theorem c1774trl_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774trl.values = true := by
  decide +kernel
theorem c1774trr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774trr.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1774trl c1774trr (by decide +kernel) c1774trl_closed c1774trr_closed
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 457117357
noncomputable def c1775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf703d0cf70f13cc40f1cfc43313f330310f3003003330cccf33331
noncomputable def c1775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3c30ccc33f38f0e33380c3ffcbcf23fc8f32cff4c3233c8c0e
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1775t⟩
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tl.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tr.values = true := by
  decide +kernel
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 521117357
noncomputable def c1776tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333cc30f3033cc00f330ccc3333303cc303303cf0cf3c30cf0000c00cf0333c00ccc
noncomputable def c1776tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc43f3103cc43331cccc70f31c0cc4c03100cc43fccc3f30cfcccff30c331
noncomputable def c1776tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c1776tlll c1776tllr
noncomputable def c1776tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fc4cff1ccfc4c3f10cfc40ff100fc70cf1333c4c0f1003c700f1033c703f1
noncomputable def c1776tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff73032c0ff4ccfd00ff4c3fdf3cf70f3d33cf7c33df00f4c33d03cf4c0fd
noncomputable def c1776tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1776tlrl c1776tlrr
noncomputable def c1776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c1776tll c1776tlr
noncomputable def c1776trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3cb3cf2cc3cb3f320c3c8f0f233cc80f32c3cc83332c0cc8c332cccc83f32
noncomputable def c1776trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc380f0e30c38030ec0c38330e0c03b3ff23ffc8f3f20cfcb33f20ffcb300e
noncomputable def c1776trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c1776trll c1776trlr
noncomputable def c1776trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff3830c3ccf38fcce0cf383fce0f33b30ce3c33b3f0e33c383f0e0c33b3cce
noncomputable def c1776trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff0f3fc3c3f0f33c303f0ccfc33f30c3cc3cf30f0cc33c30c0cc33330c33c3
noncomputable def c1776trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209091) c1776trrl c1776trrr
noncomputable def c1776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200462) c1776trl c1776trr
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c1776t⟩
theorem c1776tlll_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tlll.values = true := by
  decide +kernel
theorem c1776tllr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tllr.values = true := by
  decide +kernel
theorem c1776tll_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c1776tlll c1776tllr (by decide +kernel) c1776tlll_closed c1776tllr_closed
theorem c1776tlrl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tlrl.values = true := by
  decide +kernel
theorem c1776tlrr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tlrr.values = true := by
  decide +kernel
theorem c1776tlr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1776tlrl c1776tlrr (by decide +kernel) c1776tlrl_closed c1776tlrr_closed
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c1776tll c1776tlr (by decide +kernel) c1776tll_closed c1776tlr_closed
theorem c1776trll_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trll.values = true := by
  decide +kernel
theorem c1776trlr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trlr.values = true := by
  decide +kernel
theorem c1776trl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c1776trll c1776trlr (by decide +kernel) c1776trll_closed c1776trlr_closed
theorem c1776trrl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trrl.values = true := by
  decide +kernel
theorem c1776trrr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trrr.values = true := by
  decide +kernel
theorem c1776trr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209091) c1776trrl c1776trrr (by decide +kernel) c1776trrl_closed c1776trrr_closed
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200462) c1776trl c1776trr (by decide +kernel) c1776trl_closed c1776trr_closed
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 585117357
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0c800f103cf4cf3130cc433310fcc4c03133f303fcc30f30003030330cccc0cf30cc31
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c0c0300c0c3c0e3ffc8300e0000cf3f23f3cb33f23c3cb3332cfccb30f2cf3cb3ff2
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 713117357
noncomputable def c1778tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf133cc43f31330c43fcc300c433310cf30c0cc333303c0c000c0300c0fc30cfcc
noncomputable def c1778tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf30f03800f33ffc8f3f2cffc8300e3f3cb3f323c3cb3032030f40f3dcf0cb33f2
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1778t⟩
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tl.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tr.values = true := by
  decide +kernel
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 1033117357
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd333f40ff103cc400f103cf40fcc300c4c0cc000c003f00cf303331
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc3ff30cf383fce033cc33f20ffc8f0f233ff730323f3c8300e
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 1097117357
noncomputable def c1780tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3fd333f403fd33cf4c03d03cf4c0fd00fc43331003c433cc000c0c0cc300c40ff1
noncomputable def c1780tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30cfcc0ff3033cc3fce0c3cc3cf30f338300e0c338f0f233ff730323f3c833ce
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1780t⟩
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tl.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tr.values = true := by
  decide +kernel
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 1161117357
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ff40ffd333f40f3d303f403fd003c4c0310ccc4c0cc000c00ff00cf300ff1
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30ffcc0cf303f383fce0cfcc0ff20c038fcf2cc0c8f0f200fc833ce
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 1225117357
noncomputable def c1782t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc0ff30c038f0f23f3c80cf303cf43331003c433cc000c0c0cc300c73032
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1782t⟩
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782t.values = true := by
  decide +kernel
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1783M : Machine 4 := unpackMachine4 136997377
noncomputable def c1783tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbaa4ecc6ec40553aae91d2aa4ecc6ec5526000091d0000000ca0400038e3281649800024759240000281549877663219261dd98c80154001dc5000000001800001571c601924000771400007755c500550000281
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaa91dd563bbaa4001d8ee4c9000763b64ae776551800280eeaaa54ae776551a4c90000403000b571d4380003aae382000a000143a4828000382549803ba55657500ee9652a8a0000e0a4c900eeca2
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2527918758833) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x7764eeabaae01dd571c0038000), (unpackWindows 12 3 5 0x64aea95e4c95d522aa4c9315264aea0154c9200028000), c1783t⟩
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783tl.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2527918758833) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 200997377
noncomputable def c1784tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5400002812a25775f2c22895dd7cb02a24775f2c28ba5dd772c9329775dcb22891dd7cb0a2e8775dcb24ca00077140000775dc500540007714000000006000005dc7180a2e8001dc524ca1dd772c
noncomputable def c1784tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x445003ba5751143aee95d0150ebe63268ba5dd75b99329775d6e51143af98c9a2e8775d6e68ba00075b99328001d6e400038e328193280000a0400000032810150ebba4764ca1dd75b9
noncomputable def c1784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798708064897) c1784tll c1784tlr
noncomputable def c1784trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x11263aeebd25d16ebbaf49945baeebd2651603baf4800280eeba25d1603baf4912600eebd265160002878002ddc740e5d1600028780003aee3825d0a0000e099428000382000a00010391260000a1e
noncomputable def c1784trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a25775d8ee2895dd763b2a24775d8ee288ddd74668a24001d8ee2891dd763b8a22775d1991263aeea5e2a22775d199745baeea5e651603ba97912600eea5e6516ebba978a88ddd7466
noncomputable def c1784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599205206622) c1784trl c1784trr
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722225595266) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1775ceebbaee01dd771c0038000), (unpackWindows 13 3 5 0x4994a2e91448a8945112a228931945ae8b445002a00028000), c1784t⟩
theorem c1784tll_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tll.values = true := by
  decide +kernel
theorem c1784tlr_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tlr.values = true := by
  decide +kernel
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798708064897) c1784tll c1784tlr (by decide +kernel) c1784tll_closed c1784tlr_closed
theorem c1784trl_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784trl.values = true := by
  decide +kernel
theorem c1784trr_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784trr.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599205206622) c1784trl c1784trr (by decide +kernel) c1784trl_closed c1784trr_closed
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722225595266) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 392997377
noncomputable def c1785tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x82ec776dcb11db00077140000776dc500081ddb72c0150001dc520bb0007714000000006000006dc71800001b76c602cbb0007714
noncomputable def c1785tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb941ddb774015003b27400543b6c9d0000bb76dd92cbb6ddb72c476c776dcb00086ddb72c82edb76dcb11db6ddb72c
noncomputable def c1785tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3073885714220) c1785tlll c1785tllr
noncomputable def c1785tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2e50001fac40543b6ea1d000a764f284002ed93ca10000000ca0400038e328101500000a06cbb0000281476c0000a040003b63281
noncomputable def c1785tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x86ddb5b982ec776d6e6cbb1ddb5b9476c776d6e51db00075b92e51b76fac60bb00075b9b2ec001d6e40081ddb5b9
noncomputable def c1785tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 795674001073) c1785tlrl c1785tlrr
noncomputable def c1785tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 795757885300) c1785tll c1785tlr
noncomputable def c1785trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb71d03bb6280003820000edb8e08002800040e0150edba9b4a828000382b2edb76d6e51db6ddb5b9015003ba9b57628000382
noncomputable def c1785trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5c80ec44e000a03bb68805cbb6eda20000edbb70bb658000b1e000bb76d0380003b6e8165d960002c7b28e8000b1e
noncomputable def c1785trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 702395406) c1785trll c1785trlr
noncomputable def c1785trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10580eeb6e5d96edbb76bb65bb6eddaca3aedbb76b28e80eedda041603bb76976580eeddaed9603bb768105bb6edda
noncomputable def c1785trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8a6ddb63bca3aedbadb8a8a000763b2a28776d8ed765bb6eb6eed9603badbb28e80eeb6e0416edbadbbb65bb6eb6e
noncomputable def c1785trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1607795141486) c1785trrl c1785trrr
noncomputable def c1785tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24892589134) c1785trl c1785trr
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2249335879097) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6ddb3bb6edb80773b6c01d9b71c0038000), (unpackWindows 13 3 5 0x651d01728edacbb41760021db2d765820b2e5002a00028000), c1785t⟩
theorem c1785tlll_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tlll.values = true := by
  decide +kernel
theorem c1785tllr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tllr.values = true := by
  decide +kernel
theorem c1785tll_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3073885714220) c1785tlll c1785tllr (by decide +kernel) c1785tlll_closed c1785tllr_closed
theorem c1785tlrl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tlrl.values = true := by
  decide +kernel
theorem c1785tlrr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tlrr.values = true := by
  decide +kernel
theorem c1785tlr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 795674001073) c1785tlrl c1785tlrr (by decide +kernel) c1785tlrl_closed c1785tlrr_closed
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 795757885300) c1785tll c1785tlr (by decide +kernel) c1785tll_closed c1785tlr_closed
theorem c1785trll_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trll.values = true := by
  decide +kernel
theorem c1785trlr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trlr.values = true := by
  decide +kernel
theorem c1785trl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 702395406) c1785trll c1785trlr (by decide +kernel) c1785trll_closed c1785trlr_closed
theorem c1785trrl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trrl.values = true := by
  decide +kernel
theorem c1785trrr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trrr.values = true := by
  decide +kernel
theorem c1785trr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1607795141486) c1785trrl c1785trrr (by decide +kernel) c1785trrl_closed c1785trrr_closed
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24892589134) c1785trl c1785trr (by decide +kernel) c1785trl_closed c1785trr_closed
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2249335879097) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 456997377
noncomputable def c1786tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303230c34cf0d00fc4cf31003c4c00d300c4c3cc33f30c0cc000c00cf003330c331
noncomputable def c1786tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f0f0fc3c030c3ccec000f0cc30c03b33f2cffcb30f20ccc83f32cf3c830ce
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1786t⟩
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tl.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tr.values = true := by
  decide +kernel
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 712997377
noncomputable def c1787tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xda2de01e1d82c2a2de000ed82cda2de000ed82c2a2de01e1d82cb79780000781400000000001800000087607180000a8000078140000001e1d814
noncomputable def c1787tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2a2cf000f0a74017688761d9d82ef688761d9d8def688761d9d8def683b61d9d8000a83b61d9d8017683b61d9d82ef683b61d9d8000a88761d9d8
noncomputable def c1787tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3838184639199796) c1787tlll c1787tllr
noncomputable def c1787tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2ef7b6c3b3da1000056c3b3da1000bb6c3b3da10177b6c3b3da100000ec0e3281000a800000281b7978000002810000000003281000a83c3b0b1d
noncomputable def c1787tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xda2de000f05d1da2de000075d12a2de000f05d12ef7bec3b3da100005ec3b3da1000bbec3b3da10177bec3b3da1def7bec3b3da1
noncomputable def c1787tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3922488073076129) c1787tlrl c1787tlrr
noncomputable def c1787tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3838184640154228) c1787tll c1787tlr
noncomputable def c1787trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x50000040e0150500000382f2f0500000382000003c3b03822ef683c3b0b752ef6801db0b75def6801db0b75017683c3b0b75def683c3b0b75
noncomputable def c1787trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xbb3b61d44e2ed1601e14f3eded1601e14f3e45bcb000076c2ded16000f4f3e45bcb00000c1e00005000f0ea22ed16000f4f3e0151601e14f3e
noncomputable def c1787trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23746081806) c1787trll c1787trlr
noncomputable def c1787trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2ed1601db0efadef7b8761d44e45bcb000f0ee20151601db0efa0177b8761d44e2ef7b3b61d44edef7b3b61d44e000bb8761d44e2ef7b8761d44e
noncomputable def c1787trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xded1601e1d7c30151601e1d7c32ed1601e1d7c32ed16000ed7c3015163c3b0efa2ed163c3b0efaded163c3b0efaded16000ed7c3
noncomputable def c1787trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3919853473435386) c1787trrl c1787trrr
noncomputable def c1787tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25818044683342) c1787trl c1787trr
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25735475170165) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x8761d3b61d01e1d3c3b001db0000f0000ed876070000700000), (unpackWindows 17 4 5 0xda2de2a2dedef7b2ef7b0177b000bbb7978ded162ed160151645bcbdef682ef6801768000a80000500000), c1787t⟩
theorem c1787tlll_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787tlll.values = true := by
  decide +kernel
theorem c1787tllr_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787tllr.values = true := by
  decide +kernel
theorem c1787tll_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3838184639199796) c1787tlll c1787tllr (by decide +kernel) c1787tlll_closed c1787tllr_closed
theorem c1787tlrl_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787tlrl.values = true := by
  decide +kernel
theorem c1787tlrr_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787tlrr.values = true := by
  decide +kernel
theorem c1787tlr_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3922488073076129) c1787tlrl c1787tlrr (by decide +kernel) c1787tlrl_closed c1787tlrr_closed
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3838184640154228) c1787tll c1787tlr (by decide +kernel) c1787tll_closed c1787tlr_closed
theorem c1787trll_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787trll.values = true := by
  decide +kernel
theorem c1787trlr_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787trlr.values = true := by
  decide +kernel
theorem c1787trl_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23746081806) c1787trll c1787trlr (by decide +kernel) c1787trll_closed c1787trlr_closed
theorem c1787trrl_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787trrl.values = true := by
  decide +kernel
theorem c1787trrr_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787trrr.values = true := by
  decide +kernel
theorem c1787trr_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3919853473435386) c1787trrl c1787trrr (by decide +kernel) c1787trrl_closed c1787trrr_closed
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25818044683342) c1787trl c1787trr (by decide +kernel) c1787trl_closed c1787trr_closed
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25735475170165) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 1096997377
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30034c30d303c403f130fc4cccc300c4c0cc000c00cf00333000f1
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03cf0cf30f33b3ccec00cf300e0c33b333200cc833320c03b30ce
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 73037377
noncomputable def c1789tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xbb41d9762c72e8001d8528ba00076140000765d8500540007614000000006000005d871800001765c6010ba0007614
noncomputable def c1789tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa2e9765d8b10ba5d9762c72e9765d8b0bb45d9762c42e8765d8b1cba1d9762ca2e8765d8b00075d9762c
noncomputable def c1789tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1910076972) c1789tlll c1789tllr
noncomputable def c1789tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5432ec91d0000000ca0400030e32810000cb8ca050ba00002810170cbb2320002dd9766c01500000a068ba0000281
noncomputable def c1789tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa2e8765d6c50ba1d975b172e8765d6c4bb41d975b142e8001d6c5cba00075b1a2e8001d6c40071d975b1
noncomputable def c1789tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 804232656305) c1789tlrl c1789tlrr
noncomputable def c1789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24697030856) c1789tll c1789tlr
noncomputable def c1789trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8280003820150cbb25740029d91de1000b76477868ba5d975b1001d765d6c50ba5d975b172e9765d6c405400ec95d
noncomputable def c1789trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d16000287800032ec716da1600028780029d9740e0000cbb0e08002800040e000b761d038002dd9740e
noncomputable def c1789trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1598398923650) c1789trll c1789trlr
noncomputable def c1789trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe5b2ecbd2039603b2f4974580ecbd2da16cbb2f4805db2ec4460176cbb2e8800032ecbba017603b111b68580ecbd2
noncomputable def c1789trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb764b08d745b2eca5e000a764b08f685b2eca5eda1603b29780e580eca5e5d1603b29780e5b2eca5e
noncomputable def c1789trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599257627602) c1789trrl c1789trrr
noncomputable def c1789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672058274) c1789trl c1789trr
noncomputable def c1789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 804330763697) c1789tl c1789tr
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1765cecbb2ec01d9761c0038000), (unpackWindows 12 3 5 0x17745d1cba2174001cba2c0e5ed0b2ed002a00028000), c1789t⟩
theorem c1789tlll_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tlll.values = true := by
  decide +kernel
theorem c1789tllr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tllr.values = true := by
  decide +kernel
theorem c1789tll_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1910076972) c1789tlll c1789tllr (by decide +kernel) c1789tlll_closed c1789tllr_closed
theorem c1789tlrl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tlrl.values = true := by
  decide +kernel
theorem c1789tlrr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tlrr.values = true := by
  decide +kernel
theorem c1789tlr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 804232656305) c1789tlrl c1789tlrr (by decide +kernel) c1789tlrl_closed c1789tlrr_closed
theorem c1789tl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24697030856) c1789tll c1789tlr (by decide +kernel) c1789tll_closed c1789tlr_closed
theorem c1789trll_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trll.values = true := by
  decide +kernel
theorem c1789trlr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trlr.values = true := by
  decide +kernel
theorem c1789trl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1598398923650) c1789trll c1789trlr (by decide +kernel) c1789trll_closed c1789trlr_closed
theorem c1789trrl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trrl.values = true := by
  decide +kernel
theorem c1789trrr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trrr.values = true := by
  decide +kernel
theorem c1789trr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599257627602) c1789trrl c1789trrr (by decide +kernel) c1789trrl_closed c1789trrr_closed
theorem c1789tr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672058274) c1789trl c1789trr (by decide +kernel) c1789trl_closed c1789trr_closed
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 804330763697) c1789tl c1789tr (by decide +kernel) c1789tl_closed c1789tr_closed
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 137037377
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00d30c3400f130cc4cf3100fc4c3cc33f30c0cc000c00cf003330c031
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30030f00c30cecffc8300e0f33b30f2cf3c83332cc0c803320fccb33f2
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 201037377
noncomputable def c1791tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c43ff0303300ccc0f3c033f0000c030f0033c00ff0
noncomputable def c1791tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3403cd30f340fcd30c34c0cd00fc40ff130034cccd
noncomputable def c1791tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1791tll c1791tlr
noncomputable def c1791trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc803f230fc80ff20ccc8c0f2cc0c8033230cc8ccf2
noncomputable def c1791trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f030f00c330303c0c3fce0c3383cce0cf383003
noncomputable def c1791tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1791trl c1791trr
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1791t⟩
theorem c1791tll_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tll.values = true := by
  decide +kernel
theorem c1791tlr_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tlr.values = true := by
  decide +kernel
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1791tll c1791tlr (by decide +kernel) c1791tll_closed c1791tlr_closed
theorem c1791trl_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791trl.values = true := by
  decide +kernel
theorem c1791trr_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791trr.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1791trl c1791trr (by decide +kernel) c1791trl_closed c1791trr_closed
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 393037377
noncomputable def c1792tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcc03330cccc30f30000c000c000f0033c0c0cc
noncomputable def c1792tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c34c00d3303400f1330c4c33133cc403f1
noncomputable def c1792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1792tll c1792tlr
noncomputable def c1792trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f2cccc83f32cfcc80332000cb3032cf0c83332
noncomputable def c1792trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00c3cce0c00c3c0eccfcb3ff20c03830ce
noncomputable def c1792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1792trl c1792trr
noncomputable def c1792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c1792tl c1792tr
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1792t⟩
theorem c1792tll_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tll.values = true := by
  decide +kernel
theorem c1792tlr_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tlr.values = true := by
  decide +kernel
theorem c1792tl_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1792tll c1792tlr (by decide +kernel) c1792tll_closed c1792tlr_closed
theorem c1792trl_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792trl.values = true := by
  decide +kernel
theorem c1792trr_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792trr.values = true := by
  decide +kernel
theorem c1792tr_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1792trl c1792trr (by decide +kernel) c1792trl_closed c1792trr_closed
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c1792tl c1792tr (by decide +kernel) c1792tl_closed c1792tr_closed
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 457037377
noncomputable def c1793tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c4c3cc33f300031303300ccc000c00cf000330cccc
noncomputable def c1793tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0d30034cc0d30c3403f130cc4cf31003c4000d
noncomputable def c1793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1793tll c1793tlr
noncomputable def c1793trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f2cccc83f32cfcc80332cc0c83c32cf0c83332
noncomputable def c1793trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c030f33800030c00c3c0eccfcb3ff20c03830ce
noncomputable def c1793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1793trl c1793trr
noncomputable def c1793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1793tl c1793tr
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1793t⟩
theorem c1793tll_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tll.values = true := by
  decide +kernel
theorem c1793tlr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tlr.values = true := by
  decide +kernel
theorem c1793tl_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1793tll c1793tlr (by decide +kernel) c1793tll_closed c1793tlr_closed
theorem c1793trl_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793trl.values = true := by
  decide +kernel
theorem c1793trr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793trr.values = true := by
  decide +kernel
theorem c1793tr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1793trl c1793trr (by decide +kernel) c1793trl_closed c1793trr_closed
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1793tl c1793tr (by decide +kernel) c1793tl_closed c1793tr_closed
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 521037377
noncomputable def c1794tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c4c3cc33f300031303300ccc000c00cf000330cccc
noncomputable def c1794tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0d30034cc0d30c3400f1330c4c33133cc403f1
noncomputable def c1794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c1794tll c1794tlr
noncomputable def c1794trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f2cccc83f32cfcc80332cc0c83c32cf0c83332
noncomputable def c1794trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c030c3383cce0c00c300eccfcb3ff2000383c0e
noncomputable def c1794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1794trl c1794trr
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1794t⟩
theorem c1794tll_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tll.values = true := by
  decide +kernel
theorem c1794tlr_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tlr.values = true := by
  decide +kernel
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c1794tll c1794tlr (by decide +kernel) c1794tll_closed c1794tlr_closed
theorem c1794trl_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794trl.values = true := by
  decide +kernel
theorem c1794trr_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794trr.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1794trl c1794trr (by decide +kernel) c1794trl_closed c1794trr_closed
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 777037377
noncomputable def c1795tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03133330f3cc300c4f0cc000c00cf0303300ccc
noncomputable def c1795tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03230034c30dcc0c803f1003c4c0f1333c4c3f1
noncomputable def c1795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1795tll c1795tlr
noncomputable def c1795trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ecc038330eccc3bfcf20cccb3332fc3c8300e
noncomputable def c1795trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0cf30330f0cf3cce0c33b30ce0f3383033
noncomputable def c1795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c1795trl c1795trr
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 5 3 2 0xfcc3300), c1795t⟩
theorem c1795tll_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tll.values = true := by
  decide +kernel
theorem c1795tlr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tlr.values = true := by
  decide +kernel
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1795tll c1795tlr (by decide +kernel) c1795tll_closed c1795tlr_closed
theorem c1795trl_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795trl.values = true := by
  decide +kernel
theorem c1795trr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795trr.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c1795trl c1795trr (by decide +kernel) c1795trl_closed c1795trr_closed
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 841037377
noncomputable def c1796tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ccc33330f0cc0c33330cc033303cf0cf3c30cf0000c00cf0333c0c0cc
noncomputable def c1796tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f1303c4c0310ff333fcc003c40fccc3f3033cccf330fcccccf30cfcc
noncomputable def c1796tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c1796tlll c1796tllr
noncomputable def c1796tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c00d30c34cff103fc70ff130034c3f10cfc403f1c33c4ccf1c0fc733f1
noncomputable def c1796tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x332c0cc8f03233f373032fc0c803cdc0f34c0cd33c37cf0d33334c3cd
noncomputable def c1796tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c1796tlrl c1796tlrr
noncomputable def c1796tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1796tll c1796tlr
noncomputable def c1796trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f23f3c8ff320fccb3f32ffcc80f32c3cc8f3320cccb3332fccc8cf32
noncomputable def c1796trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330e03c38c30e00c3b030e0cc38fff20c0383ff2ccfc8f3f2cffcb300e
noncomputable def c1796trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1796trll c1796trlr
noncomputable def c1796trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcecff3833cecf338fcceccf3b30ce3c33b3f0e33c383f0e0c3383cce
noncomputable def c1796trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccf3f3303ccf0f3333cccfc330cccc3c33cc0ccf033cf0cf3333
noncomputable def c1796trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1796trrl c1796trrr
noncomputable def c1796tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200462) c1796trl c1796trr
noncomputable def c1796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1796tl c1796tr
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c1796t⟩
theorem c1796tlll_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tlll.values = true := by
  decide +kernel
theorem c1796tllr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tllr.values = true := by
  decide +kernel
theorem c1796tll_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c1796tlll c1796tllr (by decide +kernel) c1796tlll_closed c1796tllr_closed
theorem c1796tlrl_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tlrl.values = true := by
  decide +kernel
theorem c1796tlrr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tlrr.values = true := by
  decide +kernel
theorem c1796tlr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c1796tlrl c1796tlrr (by decide +kernel) c1796tlrl_closed c1796tlrr_closed
theorem c1796tl_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1796tll c1796tlr (by decide +kernel) c1796tll_closed c1796tlr_closed
theorem c1796trll_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796trll.values = true := by
  decide +kernel
theorem c1796trlr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796trlr.values = true := by
  decide +kernel
theorem c1796trl_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1796trll c1796trlr (by decide +kernel) c1796trll_closed c1796trlr_closed
theorem c1796trrl_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796trrl.values = true := by
  decide +kernel
theorem c1796trrr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796trrr.values = true := by
  decide +kernel
theorem c1796trr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1796trrl c1796trrr (by decide +kernel) c1796trrl_closed c1796trrr_closed
theorem c1796tr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200462) c1796trl c1796trr (by decide +kernel) c1796trl_closed c1796trr_closed
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1796tl c1796tr (by decide +kernel) c1796tl_closed c1796tr_closed
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 1033037377
noncomputable def c1797tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f30cccc30f30c0cc000c00cf0003300ccc
noncomputable def c1797tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c34c00d3303400f1330c4c33133cc403f1
noncomputable def c1797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1797tll c1797tlr
noncomputable def c1797trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c83f32cfcc83332cc0cb3c3200ccb3332
noncomputable def c1797trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cc3cce0c0cc3c0eccfcb3ff20c03830ce
noncomputable def c1797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1797trl c1797trr
noncomputable def c1797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c1797tl c1797tr
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1797t⟩
theorem c1797tll_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tll.values = true := by
  decide +kernel
theorem c1797tlr_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tlr.values = true := by
  decide +kernel
theorem c1797tl_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1797tll c1797tlr (by decide +kernel) c1797tll_closed c1797tlr_closed
theorem c1797trl_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797trl.values = true := by
  decide +kernel
theorem c1797trr_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797trr.values = true := by
  decide +kernel
theorem c1797tr_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1797trl c1797trr (by decide +kernel) c1797trl_closed c1797trr_closed
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c1797tl c1797tr (by decide +kernel) c1797tl_closed c1797tr_closed
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 1097037377
noncomputable def c1798tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf1303c40cf133cc4cc3130cc400f133f30cccc30f30c0cc000c00cf003330c031
noncomputable def c1798tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x332cc0cb3c3230f340ccd33334cfcd00334c30d33c34c00d30fc4cff133034c0cd
noncomputable def c1798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1798tll c1798tlr
noncomputable def c1798trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0eccc383f0ecf03b300e0f038330ecffcb3cf2ccfcb3f32cccc83f32cc3c8300e
noncomputable def c1798trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f330cccf3c3300ccf3333cc0cf3fce0c0cf3ccecc3383cceccf383c33
noncomputable def c1798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1798trl c1798trr
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1798t⟩
theorem c1798tll_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tll.values = true := by
  decide +kernel
theorem c1798tlr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tlr.values = true := by
  decide +kernel
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1798tll c1798tlr (by decide +kernel) c1798tll_closed c1798tlr_closed
theorem c1798trl_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798trl.values = true := by
  decide +kernel
theorem c1798trr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798trr.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1798trl c1798trr (by decide +kernel) c1798trl_closed c1798trr_closed
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 1161037377
noncomputable def c1799tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf31003c4cc3133f30c03130cc40ccc3333003f0000c00cf030330c3cc
noncomputable def c1799tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33334c3cd03c34cf0d30334cc0d00c34c00d03fc4000d03034c30d
noncomputable def c1799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1799tll c1799tlr
noncomputable def c1799trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff20c03b3cf2003cb30f2ccfcb33320fcc80332cc0cb3c320cccb3f32
noncomputable def c1799trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc3f330c0cc0c330f0cc33ce0ff380cce0033830ce0f3380033
noncomputable def c1799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1799trl c1799trr
noncomputable def c1799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1799tl c1799tr
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1799t⟩
theorem c1799tll_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tll.values = true := by
  decide +kernel
theorem c1799tlr_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tlr.values = true := by
  decide +kernel
theorem c1799tl_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1799tll c1799tlr (by decide +kernel) c1799tll_closed c1799tlr_closed
theorem c1799trl_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799trl.values = true := by
  decide +kernel
theorem c1799trr_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799trr.values = true := by
  decide +kernel
theorem c1799tr_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1799trl c1799trr (by decide +kernel) c1799trl_closed c1799trr_closed
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1799tl c1799tr (by decide +kernel) c1799tl_closed c1799tr_closed
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 73077377
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca0400030e328144d403b215113542ee85401500000a040005dd56140150c85dd300540007614000000006000005587180000076558500543a1774c
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a2676554cca89ddd5533000b0bbaa88a899d90baa2a277742ea8002800040e000b561d03800032ac3820150eab2674a8280003820000eab0e0800280ecaa2
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22601714077) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3a17642f7754ecaddd03b210bb9d5632ac01d9561c0038000), (unpackWindows 4 3 5 0x2a2602a00028000), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22601714077) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 137077377
noncomputable def c1801tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf400f100fc4c03d03330cccc000c00cf030330c031
noncomputable def c1801tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc30f33b3003cc30c300e00cc83332cccc830ce
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1801t⟩
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tl.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tr.values = true := by
  decide +kernel
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 393077377
noncomputable def c1802tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcccc30f3000cc303300ccc33030c30c000c00cf030030cf0c
noncomputable def c1802tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3d0c0c8c03d330f4c33d33cc400f1300c4cc3130cc403f1
noncomputable def c1802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c1802tll c1802tlr
noncomputable def c1802trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f2cffcb3f32cc3cb3cf20cccb33320f0cb3c3200cc83f32
noncomputable def c1802trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c3cff0f3f03cc30f3cc3cc00f3c030f03830ce0f33b3303
noncomputable def c1802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1802trl c1802trr
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1802t⟩
theorem c1802tll_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tll.values = true := by
  decide +kernel
theorem c1802tlr_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tlr.values = true := by
  decide +kernel
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c1802tll c1802tlr (by decide +kernel) c1802tll_closed c1802tlr_closed
theorem c1802trl_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802trl.values = true := by
  decide +kernel
theorem c1802trr_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802trr.values = true := by
  decide +kernel
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1802trl c1802trr (by decide +kernel) c1802trl_closed c1802trr_closed
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 457077377
noncomputable def c1803tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33d003c403f1300f40ccc000c00cf030330c031
noncomputable def c1803tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf30f3003cc30c30ce00cc833320c0383cce
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1803t⟩
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tl.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tr.values = true := by
  decide +kernel
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 713077377
noncomputable def c1804tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x150d86657117780f0a6445f4d6b60b117d65ad82c45f50cb60b0000665981445f403b60b005400078140000000060000066071800000786605117d1dad82c
noncomputable def c1804tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x45f4d6c174517d65b05d101512cc2e7517d00f05d145f476c174400000032810001038ca05177c332a6445ded6c2991177e5b0a6401500000a040544330b9d
noncomputable def c1804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1200340273764) c1804tll c1804tlr
noncomputable def c1804trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbe96001db0afa580ed6c22a2e78534f8a8bb614d3e2a2f99534f8002e60740e000a03c32880004b303822a0a0000e080004330382000a0001038002c332ca2
noncomputable def c1804trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8bb6197c32a2f9965f0ca8bb5b0cea2a2f96c33a8a8b9e197c3be967865b2afa5b6196cabe96d6b5b0afa5e5ad6c2be970cb5b08a8b9db0cea
noncomputable def c1804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3274272593602) c1804trl c1804trr
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1201855997393) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x332cb6193c330cca5984330cb60d6c0ed800f0865b96b5ad69dad01db981c0038000), (unpackWindows 5 3 5 0x22fa2a2e02a00028000), c1804t⟩
theorem c1804tll_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804tll.values = true := by
  decide +kernel
theorem c1804tlr_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804tlr.values = true := by
  decide +kernel
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1200340273764) c1804tll c1804tlr (by decide +kernel) c1804tll_closed c1804tlr_closed
theorem c1804trl_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804trl.values = true := by
  decide +kernel
theorem c1804trr_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804trr.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3274272593602) c1804trl c1804trr (by decide +kernel) c1804trl_closed c1804trr_closed
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1201855997393) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1805M : Machine 4 := unpackMachine4 777077377
noncomputable def c1805tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x34db1e19834557478660d00001e1981400019966052cdb1e198340154001e052cdb00078140000000060000066071807d52001e0534db0007814
noncomputable def c1805tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb36c0000a05f57e6199547d520000a0405500002817d7598660d00556619954b36d98660d34db6619834557598660d1557e619954
noncomputable def c1805tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2155299838004) c1805tlll c1805tllr
noncomputable def c1805tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd36c7865b074db00076c17d74001db06cdb1e196c101550cc2a740554b30a9d0000000ca0400040e32817d5e0002a76cdb00076c1
noncomputable def c1805tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x555e03c2b96cdb66196c955759865b25f5d66196c9b36c7865b2555d1e196c9d36d9865b06cdb66596c1d36d9965b05f5d1e196c9
noncomputable def c1805tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3082551400129) c1805tlrl c1805tlrr
noncomputable def c1805tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3632200155777) c1805tll c1805tlr
noncomputable def c1805trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x10cc0e0aa9280003822a8a0000e09b6280003827d5f2cc2b95557c332ae5555f0cc2b95f57c330ae5555f2cc2b95f57c332ae5
noncomputable def c1805trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6d9a03c3368002c332caa2aab0ccb4faafac332d3eae9a0002c7aafa80f0d26000a0001438002e60750e6d9a0002c7800280f0caa
noncomputable def c1805trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78840706) c1805trll c1805trlr
noncomputable def c1805trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aab0cc33a9b66cb30b66ae9b2cc2d99b66c332b66ae9a03c2d99b66c330b666d9b0cc336aba6c330cda6d9a03c2d9aba6c330b66
noncomputable def c1805trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xabeb9865f2caaae6597c3abeb9965f0eafa9e197cbabea7865f0caaae6197c3abea000120eafa80077c32aaa7865f0eafae6197c3
noncomputable def c1805trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953531559146) c1805trrl c1805trrr
noncomputable def c1805tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2999632989402) c1805trl c1805trr
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153792867045) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x332ce6193c330cca598433001e1981c0038000), (unpackWindows 14 3 5 0x1f5d2abad36d66daafa95557d5eaabeba6b6cd0154faa40028000), c1805t⟩
theorem c1805tlll_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tlll.values = true := by
  decide +kernel
theorem c1805tllr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tllr.values = true := by
  decide +kernel
theorem c1805tll_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2155299838004) c1805tlll c1805tllr (by decide +kernel) c1805tlll_closed c1805tllr_closed
theorem c1805tlrl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tlrl.values = true := by
  decide +kernel
theorem c1805tlrr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tlrr.values = true := by
  decide +kernel
theorem c1805tlr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3082551400129) c1805tlrl c1805tlrr (by decide +kernel) c1805tlrl_closed c1805tlrr_closed
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3632200155777) c1805tll c1805tlr (by decide +kernel) c1805tll_closed c1805tlr_closed
theorem c1805trll_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trll.values = true := by
  decide +kernel
theorem c1805trlr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trlr.values = true := by
  decide +kernel
theorem c1805trl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78840706) c1805trll c1805trlr (by decide +kernel) c1805trll_closed c1805trlr_closed
theorem c1805trrl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trrl.values = true := by
  decide +kernel
theorem c1805trrr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trrr.values = true := by
  decide +kernel
theorem c1805trr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953531559146) c1805trrl c1805trrr (by decide +kernel) c1805trrl_closed c1805trrr_closed
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2999632989402) c1805trl c1805trr (by decide +kernel) c1805trl_closed c1805trr_closed
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153792867045) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 1033077377
noncomputable def c1806tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cf4cf3d003c403f1300f4c3cc33f30c0cc000c00cf003330c031
noncomputable def c1806tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f3cffcf3033cc3cf3cf30c03830ce00cc833320fcc83cce
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1806t⟩
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tl.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tr.values = true := by
  decide +kernel
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 73117377
noncomputable def c1807tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333000cc303300ccc33030c30c000c00cf030030cf0c
noncomputable def c1807tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3d003c403f1300f4c33133f30c031330c4cf31
noncomputable def c1807tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1807tll c1807tlr
noncomputable def c1807trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc83332cccc83f320f0cb3c3233cf43032cc0c80332
noncomputable def c1807trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc30c3383cce0c30c300ecf3cb33f2cffc83c0e
noncomputable def c1807tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1807trl c1807trr
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1807t⟩
theorem c1807tll_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tll.values = true := by
  decide +kernel
theorem c1807tlr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tlr.values = true := by
  decide +kernel
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1807tll c1807tlr (by decide +kernel) c1807tll_closed c1807tlr_closed
theorem c1807trl_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807trl.values = true := by
  decide +kernel
theorem c1807trr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807trr.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1807trl c1807trr (by decide +kernel) c1807trl_closed c1807trr_closed
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 137117377
noncomputable def c1808tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f400f100fc40ccc000c00cf030330c031
noncomputable def c1808tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30c3cce0c30c300ecc0c803320ccc830ce
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1808t⟩
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tl.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tr.values = true := by
  decide +kernel
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 201117377
noncomputable def c1809tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x71c51b41b40f217146d06d03c60f60741b40f217141d06d03c50f60741b40f057146d06d03c15c50741b40f183d80001d01400000741b4050014c0001d0140000000000c0000006d01c30050f6000074051c7141d06d03c
noncomputable def c1809tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x41b7d3150053106d05c7400000000c50150f600000140583d8000005010000101c3140402216d06df7002285b41b7dc0021c6d06df7060f61b41b40f000056d06df7002271b41b7dc0014c00000501
noncomputable def c1809tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 356071797870652) c1809tlll c1809tllr
noncomputable def c1809tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x143d86d06cf4160f61b41b3d05c7146d06cf4160f60741b3d0457146d06cf4185c51b41b3d05c7141d06cf4185c50741b3d0583d80001cf4185c5000073d0543d80001cf4115c50741b3d0543d81d06cf41
noncomputable def c1809tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2146d06cb7d02251b41b2df402141d06cb7d0002106df85c4002241b7e17102250741b2df6284c41b4176d21c5106d05db627140074176d8a13001d05db487140074176d2213106d05db6271441b4176d
noncomputable def c1809tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 149860006500205) c1809tlrl c1809tlrr
noncomputable def c1809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 500363690102593) c1809tll c1809tlr
noncomputable def c1809trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x89c6d06d42e0001401d06cc8089c1d06d42e3d83c00006078021c1d06d42e00871b41b50b8000500000c0e00015b4073038f605000007020008906df4e145305000007020000106d01c09c50f0000181e
noncomputable def c1809trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x871c41b4145e89c7106d0517a285c0074145e89c7001d05178885c0074145e0057106d05178885c41b41b528a17106d06d48871c41b41b520008906df5138015c41b41b5289c7106d06d48871c0074145e
noncomputable def c1809trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 35462304846) c1809trll c1809trlr
noncomputable def c1809trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2216d06cc7e02285b41b31f802211d06cc7e7143d06d061b8f60f41b4186e02284741b31f8f60f41b41b627143c01d061b8f60f00741b628a17106d05179c50f00741b627143d06d06d88f60f0074186e
noncomputable def c1809trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x89c6d05dc5300001b7d38a2c089c1d05dc530008906cb714c021c1d05dc5300871b417714c02216d05dc3302285b41770cc08a11d05dc3300001b7d3888c02211d05dc3300015b41770cc000841b2dc53
noncomputable def c1809trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1844758531) c1809trrl c1809trrr
noncomputable def c1809tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 149929820689502) c1809trl c1809trr
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 35462304645) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x41b7db41b1d06d06d000741b4070001c0000), (unpackWindows 21 3 6 0x2202284022102272285c22172271c21c70021c0057183d850f62171471c5057143d83dc50f005300008000140000), c1809t⟩
theorem c1809tlll_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tlll.values = true := by
  decide +kernel
theorem c1809tllr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tllr.values = true := by
  decide +kernel
theorem c1809tll_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 356071797870652) c1809tlll c1809tllr (by decide +kernel) c1809tlll_closed c1809tllr_closed
theorem c1809tlrl_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tlrl.values = true := by
  decide +kernel
theorem c1809tlrr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tlrr.values = true := by
  decide +kernel
theorem c1809tlr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 149860006500205) c1809tlrl c1809tlrr (by decide +kernel) c1809tlrl_closed c1809tlrr_closed
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 500363690102593) c1809tll c1809tlr (by decide +kernel) c1809tll_closed c1809tlr_closed
theorem c1809trll_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809trll.values = true := by
  decide +kernel
theorem c1809trlr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809trlr.values = true := by
  decide +kernel
theorem c1809trl_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 35462304846) c1809trll c1809trlr (by decide +kernel) c1809trll_closed c1809trlr_closed
theorem c1809trrl_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809trrl.values = true := by
  decide +kernel
theorem c1809trrr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809trrr.values = true := by
  decide +kernel
theorem c1809trr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1844758531) c1809trrl c1809trrr (by decide +kernel) c1809trrl_closed c1809trrr_closed
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 149929820689502) c1809trl c1809trr (by decide +kernel) c1809trl_closed c1809trr_closed
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 35462304645) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 393117377
noncomputable def c1810tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcc03330cccc30f30030c000c000f0033c0c0cc
noncomputable def c1810tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf4c03d330f400f1330c4c33133cc403f1
noncomputable def c1810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1810tll c1810tlr
noncomputable def c1810trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f2cccc83f32cfcc80332cc0c80c32cf0c83332
noncomputable def c1810trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30c3cce0c30c3c0eccfcb3ff20c03830ce
noncomputable def c1810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1810trl c1810trr
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1810t⟩
theorem c1810tll_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tll.values = true := by
  decide +kernel
theorem c1810tlr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tlr.values = true := by
  decide +kernel
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1810tll c1810tlr (by decide +kernel) c1810tll_closed c1810tlr_closed
theorem c1810trl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trl.values = true := by
  decide +kernel
theorem c1810trr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trr.values = true := by
  decide +kernel
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1810trl c1810trr (by decide +kernel) c1810trl_closed c1810trr_closed
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 457117377
noncomputable def c1811tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf4c33d003c403f1300f403cc300c4c0cc000c00cf0033300331
noncomputable def c1811tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c3cc30c3383cce0c30c30f20f3c83332cc0c8033203cc8300e
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1811t⟩
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tl.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tr.values = true := by
  decide +kernel
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 521117377
noncomputable def c1812tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33330c0cc033330ccc333c03cf0000c00cf0c33c33cf0
noncomputable def c1812tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f1333c403f1c0fc40cf1003c700f1303c70cf1
noncomputable def c1812tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1812tlll c1812tllr
noncomputable def c1812tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cf4c33df0cf4cf3d33fc4c03dccfc40ff1c3fc7c03d
noncomputable def c1812tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc332cc0c80332c0cc8c3fd333f403fdc0ff4cffd
noncomputable def c1812tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1812tlrl c1812tlrr
noncomputable def c1812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1812tll c1812tlr
noncomputable def c1812trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c38300ecc038030e33cc83f32cccc80f32c3ccb3f32
noncomputable def c1812trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ce0fc3b3f0e0c33b0f0e0cc3b330e03c38cf0e
noncomputable def c1812trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c1812trll c1812trlr
noncomputable def c1812trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c30f3fce0c30f30c30cf3b33ce0f33b3cce3f3383fce
noncomputable def c1812trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3c3f0ccfc30ff0f33c3cf30cfcc30cf0c0fc3
noncomputable def c1812trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c1812trrl c1812trrr
noncomputable def c1812tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c1812trl c1812trr
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c1812t⟩
theorem c1812tlll_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tlll.values = true := by
  decide +kernel
theorem c1812tllr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tllr.values = true := by
  decide +kernel
theorem c1812tll_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1812tlll c1812tllr (by decide +kernel) c1812tlll_closed c1812tllr_closed
theorem c1812tlrl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tlrl.values = true := by
  decide +kernel
theorem c1812tlrr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tlrr.values = true := by
  decide +kernel
theorem c1812tlr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1812tlrl c1812tlrr (by decide +kernel) c1812tlrl_closed c1812tlrr_closed
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1812tll c1812tlr (by decide +kernel) c1812tll_closed c1812tlr_closed
theorem c1812trll_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812trll.values = true := by
  decide +kernel
theorem c1812trlr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812trlr.values = true := by
  decide +kernel
theorem c1812trl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c1812trll c1812trlr (by decide +kernel) c1812trll_closed c1812trlr_closed
theorem c1812trrl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812trrl.values = true := by
  decide +kernel
theorem c1812trrr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812trrr.values = true := by
  decide +kernel
theorem c1812trr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c1812trrl c1812trrr (by decide +kernel) c1812trrl_closed c1812trrr_closed
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c1812trl c1812trr (by decide +kernel) c1812trl_closed c1812trr_closed
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 713117377
noncomputable def c1813tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03d003c403f130cc4cfcc300c4cf3103330ff0c30330f00c000c00cf03cc30c3cc
noncomputable def c1813tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf30f33830f30f03b3ff20c03830cecf3c83f32cc3c8033233cf730320cccb33f2
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1813t⟩
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tl.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tr.values = true := by
  decide +kernel
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 841117377
noncomputable def c1814tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x765d8520ba0007614a2e8001d8500540007614000000006000005d871800001765c601cba0007614
noncomputable def c1814tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x82e9765d8b0b985d9762c72e9765d8b28ba1d9762c2e60765d8b1cba1d9762c82e8765d8b00075d9762c
noncomputable def c1814tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1910076972) c1814tlll c1814tllr
noncomputable def c1814tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x150cbb267400030e32810000cb8ca068ba0000281000b765f590054000028182e80000a040000003281
noncomputable def c1814tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2e61765d6c60ba1d975b1a2e8765d6c4b981d975b172e8001d6c60ba00075b1a2e8001d6c5cba1d975b1
noncomputable def c1814tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796716463537) c1814tlrl c1814tlrr
noncomputable def c1814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798806201900) c1814tll c1814tlr
noncomputable def c1814trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d0a0000e080075d975e92a0a0000e0805432ec9dd82e9765d6c68ba5d975b1015003b27740071d975e9
noncomputable def c1814trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa03b2e8b3058000a1e5d160002878002dd9740e000a0001038002dd8740e000a765d03800032fa716
noncomputable def c1814trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53396354) c1814trll c1814trlr
noncomputable def c1814trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcc16cbb2f4974580ecbd20396cbb2f480e580ecbd20172cbb2f0805c80ec84e0172cbb213b30580ecbd2
noncomputable def c1814trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb764f28d745b2eca5e000a764f28c0e5b2eca5e039603b297b30580eca5e5d1603b297b305b2eca5e
noncomputable def c1814trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599257627602) c1814trrl c1814trrr
noncomputable def c1814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53398458) c1814trl c1814trr
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974172480945) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1765cecbb2ec01d9761c0038000), (unpackWindows 12 3 5 0x17345d20ba39742e600039745e60b039602a00028000), c1814t⟩
theorem c1814tlll_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tlll.values = true := by
  decide +kernel
theorem c1814tllr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tllr.values = true := by
  decide +kernel
theorem c1814tll_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1910076972) c1814tlll c1814tllr (by decide +kernel) c1814tlll_closed c1814tllr_closed
theorem c1814tlrl_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tlrl.values = true := by
  decide +kernel
theorem c1814tlrr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tlrr.values = true := by
  decide +kernel
theorem c1814tlr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796716463537) c1814tlrl c1814tlrr (by decide +kernel) c1814tlrl_closed c1814tlrr_closed
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798806201900) c1814tll c1814tlr (by decide +kernel) c1814tll_closed c1814tlr_closed
theorem c1814trll_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trll.values = true := by
  decide +kernel
theorem c1814trlr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trlr.values = true := by
  decide +kernel
theorem c1814trl_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53396354) c1814trll c1814trlr (by decide +kernel) c1814trll_closed c1814trlr_closed
theorem c1814trrl_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trrl.values = true := by
  decide +kernel
theorem c1814trrr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trrr.values = true := by
  decide +kernel
theorem c1814trr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599257627602) c1814trrl c1814trrr (by decide +kernel) c1814trrl_closed c1814trrr_closed
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53398458) c1814trl c1814trr (by decide +kernel) c1814trl_closed c1814trr_closed
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974172480945) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 1033117377
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf400f100fc4c03d0333003cc000c00cf030330c031
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf30c3383cce0c3cc0f32cc0c803320ccc8300e
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 1097117377
noncomputable def c1816tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff4c3fd303f4c03d30cf4ccfd00fc4c031003c4c0cc000c00cf0033300ff1
noncomputable def c1816tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc3ff30f3cc3fce0c3cc33f30f338300e0c338033233ff730320ccc833ce
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1816t⟩
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tl.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tr.values = true := by
  decide +kernel
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 1161117377
noncomputable def c1817tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1300c400f100fc4c0cc000c00cf003fc00ccc
noncomputable def c1817tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff403fd30ff40cfd30cf400fd303f4ccfd
noncomputable def c1817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1817tll c1817tlr
noncomputable def c1817trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3830ce0f3380ff2cc0c803320ccc8300e
noncomputable def c1817trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc3cf303f383fce0c3cc03f3
noncomputable def c1817tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1817trl c1817trr
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1817t⟩
theorem c1817tll_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817tll.values = true := by
  decide +kernel
theorem c1817tlr_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817tlr.values = true := by
  decide +kernel
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1817tll c1817tlr (by decide +kernel) c1817tll_closed c1817tlr_closed
theorem c1817trl_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817trl.values = true := by
  decide +kernel
theorem c1817trr_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817trr.values = true := by
  decide +kernel
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1817trl c1817trr (by decide +kernel) c1817trl_closed c1817trr_closed
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 72973397
noncomputable def c1818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f103330cc00c00f0c3c3031
noncomputable def c1818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf033038cceffc700d30cbcce
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1818t⟩
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tl.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tr.values = true := by
  decide +kernel
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 72981397
noncomputable def c1819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc703103c70f103330cc00c00f0c3c0031
noncomputable def c1819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf033038cceffc700d30cbcce
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1819t⟩
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tl.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tr.values = true := by
  decide +kernel
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 72989397
noncomputable def c1820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f103330cc00c00f0c3c3031
noncomputable def c1820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf033038ccec03403230cbcce
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1820t⟩
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tl.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tr.values = true := by
  decide +kernel
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 72997397
noncomputable def c1821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f103330cc00c00f0c3c3031
noncomputable def c1821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03333bccec034c323038003
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1821t⟩
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tl.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tr.values = true := by
  decide +kernel
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 73013397
noncomputable def c1822tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdef14bc1ae153c00076b800114bc1ae01bc52f06b801760052ea153d8014ba800000000600055000771400014bc1c5005c00076b8
noncomputable def c1822tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54d400027440005e0dda106d40a5e7077b502979c10000000ca04bb50000a1d06d54bc1d337b552f074c01540000a067b50000a1d
noncomputable def c1822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457336121164) c1822tll c1822tlr
noncomputable def c1822trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x176001d4d8aa280003829aa60000e08002800050edef77837784002829786ddaa603b778400dde0dde106f778377876a9829786d
noncomputable def c1822trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdef7783b0af6a980eec2b0037783b0ac1bdde0ec2bdaa600515780005e0e40300374bc14d81bdd2f0536def74bc14d800280eec2b
noncomputable def c1822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1459617822006) c1822trl c1822trr
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672062945) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x29700294bc00038000), (unpackWindows 12 3 5 0xdef60ded53d80bb0037b54f7b5036a54d402a80028000), c1822t⟩
theorem c1822tll_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tll.values = true := by
  decide +kernel
theorem c1822tlr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tlr.values = true := by
  decide +kernel
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457336121164) c1822tll c1822tlr (by decide +kernel) c1822tll_closed c1822tlr_closed
theorem c1822trl_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822trl.values = true := by
  decide +kernel
theorem c1822trr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822trr.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1459617822006) c1822trl c1822trr (by decide +kernel) c1822trl_closed c1822trr_closed
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672062945) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 73037397
noncomputable def c1823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc4cf103c70f1f3c40ccc3300f000c3030c3c3031
noncomputable def c1823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c303300fc03cc0fc0e3338c32ffc700d303bcce
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1823t⟩
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tl.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tr.values = true := by
  decide +kernel
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 73069397
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f103330cc00c00f0c3c3031
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf033038cceffc703d30cbcce
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 73077397
noncomputable def c1825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc4cf103c70f1f3c40ccc3300f000c3030c3c3031
noncomputable def c1825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03300c303cc0fc0e3338c32ffc703d303bcce
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1825t⟩
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tl.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tr.values = true := by
  decide +kernel
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 73093397
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f103fc4c031303300fcc003c433f003fc0f0f0000c0c0f000fc03ff0
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c0f033c33833ce0ff38cffdcc0c833fd303f4c3fd03ff4300e
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 73101397
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1c3c4cf1f3c70ccc0c70f000c00f003300f1
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0fcce0c0f303303bc0effc703d30c8cce
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 73117397
noncomputable def c1828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f133c40f1c3c7cf1c33300c03300f000c3030c3c3031
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33c0c303cc0ff03300cccef338c0ec0f4c32f03bc03
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1828t⟩
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tl.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 136965397
noncomputable def c1829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0cc323038303c0c40f100c00ccc3330f1
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1829t⟩
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  decide +kernel
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 200973397
noncomputable def c1830tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc333ff000300cc0fc33f000c00f0c3c0ff0
noncomputable def c1830tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334ff1ffc700dc3c43f1cf3303103c73f1
noncomputable def c1830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1830tll c1830tlr
noncomputable def c1830trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303b0f20fcb3f200c8c32cf34fcdff340f2
noncomputable def c1830trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0c003f338fceff3b003
noncomputable def c1830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1830trl c1830trr
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1830t⟩
theorem c1830tll_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tll.values = true := by
  decide +kernel
theorem c1830tlr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tlr.values = true := by
  decide +kernel
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1830tll c1830tlr (by decide +kernel) c1830tll_closed c1830tlr_closed
theorem c1830trl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830trl.values = true := by
  decide +kernel
theorem c1830trr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830trr.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1830trl c1830trr (by decide +kernel) c1830trl_closed c1830trr_closed
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 200981397
noncomputable def c1831tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303103330cc00c4ff000c03f0cfc3ff0
noncomputable def c1831tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33400dc034ff1c3c43f1cfc7ff1
noncomputable def c1831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1831tll c1831tlr
noncomputable def c1831trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fcbfcd0f373cd3f34c32
noncomputable def c1831trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0ffce333bcce3f38303
noncomputable def c1831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1831trl c1831trr
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1831t⟩
theorem c1831tll_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tll.values = true := by
  decide +kernel
theorem c1831tlr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlr.values = true := by
  decide +kernel
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1831tll c1831tlr (by decide +kernel) c1831tll_closed c1831tlr_closed
theorem c1831trl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trl.values = true := by
  decide +kernel
theorem c1831trr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trr.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1831trl c1831trr (by decide +kernel) c1831trl_closed c1831trr_closed
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 200989397
noncomputable def c1832tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c7ff003330cc0fc33f000c00f0c3c0ff0
noncomputable def c1832tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3700d03370cd3fc7ff1c3c43f1cfc400d
noncomputable def c1832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1832tll c1832tlr
noncomputable def c1832trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e03383f2cfc800e30c80f23f37fcd00cb0f2
noncomputable def c1832trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03cf38fce333bcce0f3bfce
noncomputable def c1832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1832trl c1832trr
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1832t⟩
theorem c1832tll_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tll.values = true := by
  decide +kernel
theorem c1832tlr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tlr.values = true := by
  decide +kernel
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1832tll c1832tlr (by decide +kernel) c1832tll_closed c1832tlr_closed
theorem c1832trl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832trl.values = true := by
  decide +kernel
theorem c1832trr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832trr.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1832trl c1832trr (by decide +kernel) c1832trl_closed c1832trr_closed
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 201013397
noncomputable def c1833tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc003300ccc03c30000c03030cc0c33c30
noncomputable def c1833tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333333ff03033333f00fcc33f300cfc03ff0
noncomputable def c1833tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3888) c1833tlll c1833tllr
noncomputable def c1833tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x334c30d33c34c00d30fc4cff1330340cf1003c4c0f130cc4cfcc300c4cc3133cc4ccf1
noncomputable def c1833tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1833tll c1833tlr
noncomputable def c1833trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc8c3f2ccfc8ccf2303cb30f2cf3cb3332cc0cb3c3203f340ccd33334c3cd33f373f32
noncomputable def c1833trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc0f33030fc0f3fcecf33b33ce0cc0f3f0eccc383f0ecf038300ecc0383c0e0cc3b30ce
noncomputable def c1833tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1833trl c1833trr
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1833t⟩
theorem c1833tlll_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tlll.values = true := by
  decide +kernel
theorem c1833tllr_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tllr.values = true := by
  decide +kernel
theorem c1833tll_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3888) c1833tlll c1833tllr (by decide +kernel) c1833tlll_closed c1833tllr_closed
theorem c1833tlr_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tlr.values = true := by
  decide +kernel
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1833tll c1833tlr (by decide +kernel) c1833tll_closed c1833tlr_closed
theorem c1833trl_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833trl.values = true := by
  decide +kernel
theorem c1833trr_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833trr.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1833trl c1833trr (by decide +kernel) c1833trl_closed c1833trr_closed
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 201029397
noncomputable def c1834tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c4c3cc03330cccc33f303ff00033003f0000c00cf00cfc0c0cc
noncomputable def c1834tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcd33f34cccd33c34c0cd30f34c00d3303403f133cc400f103fc4c30d
noncomputable def c1834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1834tll c1834tlr
noncomputable def c1834trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf2333c8c0f2cfcc800f2cc3cb333203ccb3c32cc0c83c320ccc83f32
noncomputable def c1834trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33030fc0c3fce0f33833ce00c0c300e0f038cff230fcb33f2cffc830ce
noncomputable def c1834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1834trl c1834trr
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1834t⟩
theorem c1834tll_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tll.values = true := by
  decide +kernel
theorem c1834tlr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tlr.values = true := by
  decide +kernel
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1834tll c1834tlr (by decide +kernel) c1834tll_closed c1834tlr_closed
theorem c1834trl_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834trl.values = true := by
  decide +kernel
theorem c1834trr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834trr.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1834trl c1834trr (by decide +kernel) c1834trl_closed c1834trr_closed
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 201037397
noncomputable def c1835tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f34cfcd03fc4c0cd30f34c0cc300c40ff0000c033f00ffc000f1
noncomputable def c1835tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf030fc0c33ce0ff38330303fc8cff2303c803f230fc8300e
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1835t⟩
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tl.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tr.values = true := by
  decide +kernel
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 201069397
noncomputable def c1836tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c40ccc330ff000c03f0cfc3ff0
noncomputable def c1836tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff703dc3f4ff1c3c43f1cfc7ff1
noncomputable def c1836tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1836tll c1836tlr
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0ffcef338fce0c0cc0e0fcb3f203c8ffdfff4c32c3c8cce
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1836t⟩
theorem c1836tll_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tll.values = true := by
  decide +kernel
theorem c1836tlr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tlr.values = true := by
  decide +kernel
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1836tll c1836tlr (by decide +kernel) c1836tll_closed c1836tlr_closed
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 201093397
noncomputable def c1837tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300c400f103fc43ff0000c033f003fc0c0cc
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c33ce0ff38c0f203ff4cffdcc0c8300e
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1837t⟩
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tl.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 201101397
noncomputable def c1838tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf103330ccc0c4ff000c03f0cfc3ff0
noncomputable def c1838tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7ff1c0f73f133c7cf10fc4ff1
noncomputable def c1838tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1838tll c1838tlr
noncomputable def c1838trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ec3c83f2cfc8c32cff4ffdfff40f2
noncomputable def c1838trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0ffce333bcce3f38303
noncomputable def c1838tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1838trl c1838trr
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1838t⟩
theorem c1838tll_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tll.values = true := by
  decide +kernel
theorem c1838tlr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tlr.values = true := by
  decide +kernel
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1838tll c1838tlr (by decide +kernel) c1838tll_closed c1838tlr_closed
theorem c1838trl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838trl.values = true := by
  decide +kernel
theorem c1838trr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838trr.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1838trl c1838trr (by decide +kernel) c1838trl_closed c1838trr_closed
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 201109397
noncomputable def c1839tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fd03ff400f103fc4c0fd303300fcc000c033f003fc0c031
noncomputable def c1839tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330303c0c300e0cf383fce0cfc80ff2cc0c8c0f200fc83ff2
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1839t⟩
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tl.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tr.values = true := by
  decide +kernel
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 201117397
noncomputable def c1840tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x77ee65718a0000b9d01580000a0718a00002810000000ca0518c00efde0c63003bf78318a0007814000000006000560007814000a03bf783b8c00efde0
noncomputable def c1840tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31428000382000a000183b1dc1dfbee1022803bd7b4ac28000382463077efb8718c1dfbee1c758001eef518a0007bbd023077efb87b8c1dfbee1
noncomputable def c1840tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4091493223325) c1840tll c1840tlr
noncomputable def c1840trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfdcd00c00280f0c33463a03bd9bb18e80ef66eee3a03bd9bbb8c0000a5e4630001e9780041dfba4e0170001df0b18c00077c2c630000297b1dc0007a5e
noncomputable def c1840trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31dc0017c53023003df14d18c0017c53c630005f14fb8c0017c53463003c314f18c00f0c53c63a03df0cfb8e80f7c33001077af14fb8c00f0c53
noncomputable def c1840tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1206484171827) c1840trl c1840trr
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37581945390) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3bf603bc0038000), (unpackWindows 13 3 5 0x771dc63a8c771dc7718c6308c6008c6314015800200028000), c1840t⟩
theorem c1840tll_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tll.values = true := by
  decide +kernel
theorem c1840tlr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tlr.values = true := by
  decide +kernel
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4091493223325) c1840tll c1840tlr (by decide +kernel) c1840tll_closed c1840tlr_closed
theorem c1840trl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840trl.values = true := by
  decide +kernel
theorem c1840trr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840trr.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1206484171827) c1840trl c1840trr (by decide +kernel) c1840trl_closed c1840trr_closed
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37581945390) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 1544965397
noncomputable def c1841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c00f3c0c303cc0c0c330c80f1c3c70cc00c00ccc0c4c0e
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1841t⟩
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  decide +kernel
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 2824965397
noncomputable def c1842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030f0c3cc0cc0e0c0cf03c3c703103c70cc00c00cc00c4c32
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1842t⟩
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  decide +kernel
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 7944965397
noncomputable def c1843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c70cc00c30300333031
noncomputable def c1843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0c0c3c30f303303bc0e0c0cf03
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1843t⟩
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tl.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tr.values = true := by
  decide +kernel
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 9224965397
noncomputable def c1844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030f0c3cc0cc0e0c0cf03c3c703103c70cc00c00cc00c4c32
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1844t⟩
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  decide +kernel
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 15624965397
noncomputable def c1845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8cf103c70f1f3c7cccc0c70cc00c00cc3330c31
noncomputable def c1845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f00fc33fccfff03030f303f0383033c0f0c3
noncomputable def c1845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1845tl c1845tr
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1845t⟩
theorem c1845tl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tl.values = true := by
  decide +kernel
theorem c1845tr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tr.values = true := by
  decide +kernel
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1845tl c1845tr (by decide +kernel) c1845tl_closed c1845tr_closed
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 16904965397
noncomputable def c1846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03f3c0c303cc0c0c330c80f1c3c70cc00c00ccc0c4c0e
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1846t⟩
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  decide +kernel
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 22024965397
noncomputable def c1847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03f3c0c303cc0c0c330c80f1c3c70cc00c00ccc0c4c0e
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1847t⟩
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  decide +kernel
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 392965397
noncomputable def c1848tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c73032330c4c33133cc4c3cc33f30c0cc000c00c0c33330c031
noncomputable def c1848tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0c300e0f0380003cf3cb33f2ccccb3f32cc3cb3ff2
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1848t⟩
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tl.values = true := by
  decide +kernel
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tr.values = true := by
  decide +kernel
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 456973397
noncomputable def c1849tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1003c4c0f1033c4c0cc000c00330c0cc0c031
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0f330e0cc0f300e3303730320c038330e
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1849t⟩
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tl.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 456981397
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1030340c3100cc40f3100f300fcc000c0c0cc03330c031
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c300e00c0c33030f3c833f20ccc83f320c3c83ff2
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1852M : Machine 4 := unpackMachine4 456997397
noncomputable def c1852t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c3303cc0c833320c0380c31003c40ccc000c0c0cc300c40c0d
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1852t⟩
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852t.values = true := by
  decide +kernel
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 457013397
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103034cc3130cc4cf3130f30cfcc000c0c0cc33330c031
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0f3ff20c0383c0ecc3cb3cf2cf0cb3332cfccb33f2
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 457021397
noncomputable def c1854tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c800f103034c331030c4cc3133cc4003130f30cfcc03330003000330c0cc33330c031
noncomputable def c1854tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0300c0c33030c03b33f2cffc83c0ecc3c83f32cfcc833320f0cb3c32ccccb3cf2
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1854t⟩
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tl.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tr.values = true := by
  decide +kernel
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 457029397
noncomputable def c1855tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4c3cc33f30c031303300ccc000c000f000330cccc
noncomputable def c1855tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0d03034cc0d30c3403f130cc4cf31003c4c00d
noncomputable def c1855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1855tll c1855tlr
noncomputable def c1855trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f2cccc83f32cfccb3c320c0cb30320f0c83332
noncomputable def c1855trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f030f33803030cc0c3c0eccfcb3ff20c03830ce
noncomputable def c1855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1855trl c1855trr
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1855t⟩
theorem c1855tll_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tll.values = true := by
  decide +kernel
theorem c1855tlr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tlr.values = true := by
  decide +kernel
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1855tll c1855tlr (by decide +kernel) c1855tll_closed c1855tlr_closed
theorem c1855trl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trl.values = true := by
  decide +kernel
theorem c1855trr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trr.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1855trl c1855trr (by decide +kernel) c1855trl_closed c1855trr_closed
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 457037397
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c800f103034c331030c4cc3133cc4003130f30cfcc03330003000330c0cc33330c031
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c03030cc0c3c0ecffc8300e0000f3cf2cfccb30f2cccc83c32cf0c833320fccb33f2
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 457069397
noncomputable def c1857t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c3303cc0c833320c0380c31003c40ccc000c0c0cc300c40c3d
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1857t⟩
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857t.values = true := by
  decide +kernel
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 457077397
noncomputable def c1858t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f30320c03800f1000c0c0cc300c40c3d
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1858t⟩
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858t.values = true := by
  decide +kernel
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 457093397
noncomputable def c1859tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cc33f303ff030330cccc0f3c033f0000c000f00c3c00ff0
noncomputable def c1859tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf4c03d030f4cc3d003c403f1330c4c33133cc40ff1
noncomputable def c1859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1859tll c1859tlr
noncomputable def c1859trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f32cc3cb3032cf0cb333230ff40ffd303f4ccfd00ff4cffd
noncomputable def c1859trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c33ce0ff3833030f03830ceccfcb3ff20c0383cce
noncomputable def c1859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1859trl c1859trr
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1859t⟩
theorem c1859tll_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tll.values = true := by
  decide +kernel
theorem c1859tlr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tlr.values = true := by
  decide +kernel
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1859tll c1859tlr (by decide +kernel) c1859tll_closed c1859tlr_closed
theorem c1859trl_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859trl.values = true := by
  decide +kernel
theorem c1859trr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859trr.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1859trl c1859trr (by decide +kernel) c1859trl_closed c1859trr_closed
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 457101397
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1030f4cc3130cc4cf3130f30cfcc000c0c0cc33330c031
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0f3ff20c0383c0ecc3cb3cf2cf0cb3332cfccb33f2
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 2) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 2) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 2) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 457109397
noncomputable def c1861tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c40fcc33f30c03103330cccc000c003f030330c3cc
noncomputable def c1861tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd303f4ccfd30ff40ff130cc4cf31003c40c3d
noncomputable def c1861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1861tll c1861tlr
noncomputable def c1861trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfcb30f2cf3c833f20fccb3f32cf0c83332cccc800f2
noncomputable def c1861trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0300c0c330303c0c33cecffc8300e0f0383fce
noncomputable def c1861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1861trl c1861trr
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1861t⟩
theorem c1861tll_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tll.values = true := by
  decide +kernel
theorem c1861tlr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tlr.values = true := by
  decide +kernel
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1861tll c1861tlr (by decide +kernel) c1861tll_closed c1861tlr_closed
theorem c1861trl_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861trl.values = true := by
  decide +kernel
theorem c1861trr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861trr.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1861trl c1861trr (by decide +kernel) c1861trl_closed c1861trr_closed
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 457117397
noncomputable def c1862tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c4c3cc33f30cccc000c0c0cc0333003cc
noncomputable def c1862tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0c80c3dcc0c8cf31330c4033130cc400f1
noncomputable def c1862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c1862tll c1862tlr
noncomputable def c1862tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c0f030fc0c03030c0383c0e0cc0f33f20f3cb3cf20c3cb33320fccb3f32cc3cb3ff2
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1862t⟩
theorem c1862tll_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tll.values = true := by
  decide +kernel
theorem c1862tlr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tlr.values = true := by
  decide +kernel
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c1862tll c1862tlr (by decide +kernel) c1862tll_closed c1862tlr_closed
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tr.values = true := by
  decide +kernel
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1864M : Machine 4 := unpackMachine4 520981397
noncomputable def c1864tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aa92bb5db0aaa1dad76c2aa8d6b5db0aaa5dad76c0154001dc500003a577140000000060000039071800000ec1c60000800ed76c
noncomputable def c1864tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaaa35aede12aa92bbb68400800eede12aa876bb7840555dc8a1d0000000ca0400020e32810001838ca0405535d8a1d
noncomputable def c1864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014401) c1864tll c1864tlr
noncomputable def c1864trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x553603b5ae80001dd8816000ad74aea810d80076ba000a0001438002b90750e2a8a0000e080005dc83820000d760e08002bb0750e
noncomputable def c1864trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x555dae953000a03bb0ac0001daec430154d6ba54d54dba576ba5536d6b5ae954dddad6ba55372bb5ae80004aee403
noncomputable def c1864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1463943878330) c1864trl c1864trr
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732927028705) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x1aec3a576ba52bbaed735ae3b5c03ba576ddad6b5a76b4076ddc8760ee41c0038000), (unpackWindows 5 3 5 0x1554002002a80028000), c1864t⟩
theorem c1864tll_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tll.values = true := by
  decide +kernel
theorem c1864tlr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tlr.values = true := by
  decide +kernel
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014401) c1864tll c1864tlr (by decide +kernel) c1864tll_closed c1864tlr_closed
theorem c1864trl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864trl.values = true := by
  decide +kernel
theorem c1864trr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864trr.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1463943878330) c1864trl c1864trr (by decide +kernel) c1864trl_closed c1864trr_closed
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732927028705) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 520989397
noncomputable def c1865tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x700eb66c01500000a06f741d6b8c82dd075ae3225741d6b8c80150b67632257400078c8bdd0001e32005400076140000000060000033071802dd0001e32112a00078c8
noncomputable def c1865tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x112bad71ba12deeb5c6e86f7b80f1ba12dee03c6e8657b80f1ba1016eb5c6e840542d9891d016e03c6e86f74000091d0001838ca06574000091d44a8000247512b80f1ba1
noncomputable def c1865tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1865tll c1865tlr
noncomputable def c1865trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b30740e00007661c580002d98382ba240000e0a5490000382000a000103800700ecde12dd075b25d6f7400eb92dbdeeb5c6e84002b3b1ba1ba2403c6f44a828000382
noncomputable def c1865trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x280ecc23000075b30ec05bad9d44695ee75ad11af7b9d6b4462a2475b3b8a57b8007446bdee001d11912b800744603b6001d6cae8900eb5b22dee001d118b7b9d6b446
noncomputable def c1865tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3197871618606) c1865trl c1865trr
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2575820069793) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2d9d5b3075b00761d6b01d6cc1c0038000), (unpackWindows 14 3 5 0x2f7bcaf72dee895c05ba254ba24003af744ae82dd002a00028000), c1865t⟩
theorem c1865tll_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tll.values = true := by
  decide +kernel
theorem c1865tlr_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tlr.values = true := by
  decide +kernel
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1865tll c1865tlr (by decide +kernel) c1865tll_closed c1865tlr_closed
theorem c1865trl_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865trl.values = true := by
  decide +kernel
theorem c1865trr_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865trr.values = true := by
  decide +kernel
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3197871618606) c1865trl c1865trr (by decide +kernel) c1865trl_closed c1865trr_closed
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2575820069793) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 521013397
noncomputable def c1866tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x4801cd39f052923a134e7c00014e71664a0a54a34e84e5429529b3a13950014a0001ce1400000e71b3850000039c1c3000000000000c0000003881c3000000166500c00000538859928
noncomputable def c1866tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x29529b3885564a54a34e7155900528d39c5874014a2166554100529c599550400002166501500001c599405400007070c501000000003140400002070c5010000194031404014a6ce2161d
noncomputable def c1866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1417339208961) c1866tll c1866tlr
noncomputable def c1866trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x14d39c6ca8049f0001cd3a000156650283800001ce7121654a55c6ce8488000500000a0e00014e207283800006ce2070214a48e84e7dc452850000070200000d39c1c08000539c1ca0e
noncomputable def c1866trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1cd39c4b0052a134e712c000071b388030001401ce70ac52953a139c2b14a54e716299952951cd3a1722927db3a134e8014a84e7125614a54e2162999529584d3a172
noncomputable def c1866tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 181003694394682) c1866trl c1866trr
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 77316988785) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 6 0x1b3a134e84d39c39c6dc59921664e7163885966503a139c6ce84d38734e00738e84d00735b38839c1ce2070001c0000), (unpackWindows 7 3 6 0x529514a48001229528014a000140000), c1866t⟩
theorem c1866tll_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866tll.values = true := by
  decide +kernel
theorem c1866tlr_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866tlr.values = true := by
  decide +kernel
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1417339208961) c1866tll c1866tlr (by decide +kernel) c1866tll_closed c1866tlr_closed
theorem c1866trl_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866trl.values = true := by
  decide +kernel
theorem c1866trr_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866trr.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 181003694394682) c1866trl c1866trr (by decide +kernel) c1866trl_closed c1866trr_closed
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 77316988785) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 521029397
noncomputable def c1867tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031330c4c3cc03f30cfcc30330cccc000c000f00033003cc
noncomputable def c1867tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c8cc0d30c34cf0d003c403f130cc40f3133cc4c00d
noncomputable def c1867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1867tll c1867tlr
noncomputable def c1867trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f2ccfcb30f20f3cb3cf2ccccb3f32030c83c32cf0c830f2
noncomputable def c1867trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c03030cc0c0f030f03830cecffc8300e030383cce
noncomputable def c1867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1867trl c1867trr
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1867t⟩
theorem c1867tll_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tll.values = true := by
  decide +kernel
theorem c1867tlr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tlr.values = true := by
  decide +kernel
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1867tll c1867tlr (by decide +kernel) c1867tll_closed c1867tlr_closed
theorem c1867trl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trl.values = true := by
  decide +kernel
theorem c1867trr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trr.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1867trl c1867trr (by decide +kernel) c1867trl_closed c1867trr_closed
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 521037397
noncomputable def c1868tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031030c4cfcc30f300fcc000c40ccc3333000cc000c000f03033003cc
noncomputable def c1868tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cb303233034c30d33c3400f100fc40f3100cc4c33133cc4c00d
noncomputable def c1868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1868tll c1868tlr
noncomputable def c1868trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f20ffcb3cf2cc3c83cf20cfc83f32cfcc833320f0cb3c32cccc830f2
noncomputable def c1868trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c3f030f00c03030cc0c30ce0f3380c0e00038300e0f0383003
noncomputable def c1868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1868trl c1868trr
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1868t⟩
theorem c1868tll_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tll.values = true := by
  decide +kernel
theorem c1868tlr_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tlr.values = true := by
  decide +kernel
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1868tll c1868tlr (by decide +kernel) c1868tll_closed c1868tlr_closed
theorem c1868trl_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868trl.values = true := by
  decide +kernel
theorem c1868trr_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868trr.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1868trl c1868trr (by decide +kernel) c1868trl_closed c1868trr_closed
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 521069397
noncomputable def c1869tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c40fcc33f30c0313333003cc000c000f030330c3cc
noncomputable def c1869tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3d300f4cc3d30cf400f130cc40f3133cc403f1
noncomputable def c1869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1869tll c1869tlr
noncomputable def c1869trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc83cf2cf3c833f2cfcc830f2030cb3c32ccccb30f2
noncomputable def c1869trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f030f338330303c0c3c0ecffc8300e0303830ce
noncomputable def c1869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1869trl c1869trr
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1869t⟩
theorem c1869tll_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tll.values = true := by
  decide +kernel
theorem c1869tlr_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tlr.values = true := by
  decide +kernel
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1869tll c1869tlr (by decide +kernel) c1869tll_closed c1869tlr_closed
theorem c1869trl_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869trl.values = true := by
  decide +kernel
theorem c1869trr_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869trr.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1869trl c1869trr (by decide +kernel) c1869trl_closed c1869trr_closed
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 521077397
noncomputable def c1870tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa962ed76c01540000a04aa91dad76c2aa4d6b5db0aa95dad76c0154001dc500003b177140000000060000039071800000ec1c60000800ed76c
noncomputable def c1870tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa2800038200017720e08aa935aedf12aa576bb7c4aa962eedf10154d762a7400800eede10000838ca0400060e328101557722a74aa91daedf1
noncomputable def c1870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1870tll c1870tlr
noncomputable def c1870trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x152dddad6ba54b78bb5ae952d80ed6ba54b676b5ae952db5ad6ba00007762058002b5d8baa000a0001438002b90750e000aec1d43810d80076ba
noncomputable def c1870trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaaab5aee632aab76bb98c05535aec4b015576bb12caaa9daee632aab8bbb88c00280eec2b0154d7725580555ddc95600018bb900c0001daec43
noncomputable def c1870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1455384786618) c1870trl c1870trr
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56460162) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x35d8762f8bbaed735ae3b5c03bb176ddad6b5a76b4076ddc8760ee41c0038000), (unpackWindows 5 3 5 0x1552002002a80028000), c1870t⟩
theorem c1870tll_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tll.values = true := by
  decide +kernel
theorem c1870tlr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tlr.values = true := by
  decide +kernel
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1870tll c1870tlr (by decide +kernel) c1870tll_closed c1870tlr_closed
theorem c1870trl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870trl.values = true := by
  decide +kernel
theorem c1870trr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870trr.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1455384786618) c1870trl c1870trr (by decide +kernel) c1870trl_closed c1870trr_closed
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56460162) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 521093397
noncomputable def c1871tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcc33f3003cc30330cccc30f3033f003fc030f0000c000f00f3c03ff0
noncomputable def c1871tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3d303f4cc3d03fc4c03d30cf4cf31003c4c331330c4033103cc403f1
noncomputable def c1871tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1871tll c1871tlr
noncomputable def c1871trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf2cf3c830f2ccccb3f32cc3cb3032030c80ffd00ff4c3fd33ff73c32
noncomputable def c1871trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf030fc0c3fce0f33833ce0cc0c0c0e0f03b3ff2ccfc83ff20c03830ce
noncomputable def c1871tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1871trl c1871trr
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1871t⟩
theorem c1871tll_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tll.values = true := by
  decide +kernel
theorem c1871tlr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tlr.values = true := by
  decide +kernel
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1871tll c1871tlr (by decide +kernel) c1871tll_closed c1871tlr_closed
theorem c1871trl_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871trl.values = true := by
  decide +kernel
theorem c1871trr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871trr.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1871trl c1871trr (by decide +kernel) c1871trl_closed c1871trr_closed
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 521101397
noncomputable def c1872tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb582d6b66401500000a04b581d6b664001cb5ad9900572d6b664001c03ad9900071d6b6640000000060000032c71800150001d8500571d6b664
noncomputable def c1872tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d60b5b3364b581d6ccd9001cb5b33640572d6ccd9001c03b33640071d6ccd90001638ca040542d9699d000acb4ea840571d6ccd9
noncomputable def c1872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1872tll c1872tlr
noncomputable def c1872trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xec9d6b5b22bb275ad6c80ec80eb5b22bb203ad6cab0c80eb5b200007659c580002d967160000b658e08002800040e000acb1d0380ec80075b2
noncomputable def c1872trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16ab5b2d0c0001d6cb3b0000b5b2cec002ad6cb3b016ab65a138002ad9675603b2b5ad6c8aecad6b5b2ac32b5ad6c800280ecb23
noncomputable def c1872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2958323791282) c1872trl c1872trr
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722225595266) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x16cb2d6c3ad803b16b59d6b01d6cb1c0038000), (unpackWindows 7 3 5 0x2d4b5800ae001c02a00028000), c1872t⟩
theorem c1872tll_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tll.values = true := by
  decide +kernel
theorem c1872tlr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tlr.values = true := by
  decide +kernel
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1872tll c1872tlr (by decide +kernel) c1872tll_closed c1872tlr_closed
theorem c1872trl_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872trl.values = true := by
  decide +kernel
theorem c1872trr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872trr.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2958323791282) c1872trl c1872trr (by decide +kernel) c1872trl_closed c1872trr_closed
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722225595266) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 521109397
noncomputable def c1873tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c40fcc33f30c0313333003cc000c000f030330c3cc
noncomputable def c1873tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3d300f4cc3d30cf400f130cc40f3133cc403f1
noncomputable def c1873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1873tll c1873tlr
noncomputable def c1873trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc83cf2cf3c833f2cfcc830f2030cb3c32ccccb30f2
noncomputable def c1873trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f030f338330303c0c3c0ecffc8300e0303830ce
noncomputable def c1873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1873trl c1873trr
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1873t⟩
theorem c1873tll_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tll.values = true := by
  decide +kernel
theorem c1873tlr_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tlr.values = true := by
  decide +kernel
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1873tll c1873tlr (by decide +kernel) c1873tll_closed c1873tlr_closed
theorem c1873trl_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873trl.values = true := by
  decide +kernel
theorem c1873trr_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873trr.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1873trl c1873trr (by decide +kernel) c1873trl_closed c1873trr_closed
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 521117397
noncomputable def c1874tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3330c0cc0333000cc0f3c33cf0c03330cf0cc3c00cf0303c00030003c300f00c3c0ccf0
noncomputable def c1874tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf1c3cc4cf3130cc40331c0cc40f31300c70fcc33f30c3cc00f3303cc03f30cc31
noncomputable def c1874tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52428) c1874tlll c1874tllr
noncomputable def c1874tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc3d300f7c03dc3fc733f103fc4cff130fc403f1c0fc70cf1303c40cf1333c433f1
noncomputable def c1874tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c32c30c8cc32cc0c8c3fd33ff40c3200ff4c0fd333f4cf3d30cf7c33df3cf703fd
noncomputable def c1874tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248893) c1874tlrl c1874tlrr
noncomputable def c1874tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1874tll c1874tlr
noncomputable def c1874trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc03b3ff20c03b33f2cf3c833f20ffcb30f2cfcc830f233ccb333203ccb0f320fcc83cf2
noncomputable def c1874trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ce0fc3b3f0ec3c3b330e03c38cf0e30c38030ec0c383c0ec3038cc0ecf038330e
noncomputable def c1874trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c1874trll c1874trlr
noncomputable def c1874trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f03ccc0c0f0330c0c0303c0c0c33030ff3833ceccf3b3cce3c3383cce3f33b3fce
noncomputable def c1874trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc333f0c3fc303f0c33c3ccf0f0fc3cf30cf0c30f30c30c30fc0f3f03cc30cfcc3
noncomputable def c1874trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52995) c1874trrl c1874trrr
noncomputable def c1874tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c1874trl c1874trr
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0x3f30ccc00), c1874t⟩
theorem c1874tlll_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tlll.values = true := by
  decide +kernel
theorem c1874tllr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tllr.values = true := by
  decide +kernel
theorem c1874tll_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52428) c1874tlll c1874tllr (by decide +kernel) c1874tlll_closed c1874tllr_closed
theorem c1874tlrl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tlrl.values = true := by
  decide +kernel
theorem c1874tlrr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tlrr.values = true := by
  decide +kernel
theorem c1874tlr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248893) c1874tlrl c1874tlrr (by decide +kernel) c1874tlrl_closed c1874tlrr_closed
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1874tll c1874tlr (by decide +kernel) c1874tll_closed c1874tlr_closed
theorem c1874trll_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trll.values = true := by
  decide +kernel
theorem c1874trlr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trlr.values = true := by
  decide +kernel
theorem c1874trl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c1874trll c1874trlr (by decide +kernel) c1874trll_closed c1874trlr_closed
theorem c1874trrl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trrl.values = true := by
  decide +kernel
theorem c1874trrr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trrr.values = true := by
  decide +kernel
theorem c1874trr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52995) c1874trrl c1874trrr (by decide +kernel) c1874trrl_closed c1874trrr_closed
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c1874trl c1874trr (by decide +kernel) c1874trl_closed c1874trr_closed
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 1864965397
noncomputable def c1875tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1003c4c0f1033c4c0cc000c00330c0cc0c031
noncomputable def c1875tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303f33030303f330e0c03b300e0cc383303
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1875t⟩
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tl.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tr.values = true := by
  decide +kernel
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 3144965397
noncomputable def c1876tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c40fcc33f3003cc000c0c0cc33330c3cc
noncomputable def c1876tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccb3032cf0c8cf3100cc4c33103cc400f1
noncomputable def c1876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1876tll c1876tlr
noncomputable def c1876tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c0f030fc0c0c030f03800030cc0f3ff2ccfc83ff2cf3c830f2cc3c83cf20cfc8300e
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1876t⟩
theorem c1876tll_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tll.values = true := by
  decide +kernel
theorem c1876tlr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tlr.values = true := by
  decide +kernel
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1876tll c1876tlr (by decide +kernel) c1876tll_closed c1876tlr_closed
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tr.values = true := by
  decide +kernel
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 8264965397
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1cc0c8cc3130cc4cf3130f30cfcc000c0c0cc33330c031
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030303c300e0f0383303cf3cb33f2ccccb3f32cc3cb3ff2
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 9544965397
noncomputable def c1878tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c320c0cb303233cc4cc3130cc400f1000c4c3cc33f30c0cc000c000cc33330c031
noncomputable def c1878tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c0c0f00c0c00030300c33030c03b33f2cffcb30f2ccccb3f32cf3c83c0e
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1878t⟩
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tl.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tr.values = true := by
  decide +kernel
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 22344965397
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1cc0c8cc3130cc4cf3130f30cfcc000c0c0cc33330c031
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03030fc300e0f0383303cf3cb33f2ccccb3f32cc3cb3ff2
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 712973397
noncomputable def c1880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc333ccccc32cf34fcd303b0f1c0c40f1033003033c3cf0c3303cd
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1880t⟩
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  decide +kernel
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 712981397
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3703103c70f103330cc00c0cf0f3c0031
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333038333ccccfcdc3343cdcf34c32
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 712989397
noncomputable def c1882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xd3fc7ff10fc40f1c3c73f1c333cf003330f000c00f033c3031
noncomputable def c1882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33f33b0ce3338333303803230c8fcd0f373cdff340ce
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1882t⟩
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tl.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tr.values = true := by
  decide +kernel
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 713013397
noncomputable def c1883tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33000cc03330cccc03c30000c03030cc0c33c30
noncomputable def c1883tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c3ffc0030c30c30fcf0cfcc0ff303c3c0f3f0
noncomputable def c1883tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c1883tlll c1883tllr
noncomputable def c1883tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1330c4c33133cc4cfcc30330cccc30f30c031
noncomputable def c1883tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c34cc0d30c34cff1033c4ccf130fc4c00d
noncomputable def c1883tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c1883tlrl c1883tlrr
noncomputable def c1883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c1883tll c1883tlr
noncomputable def c1883trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcd30f3433cdccf343ccd303340ccd333373ccd
noncomputable def c1883trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff2cc3cb3cf2ccfcb3332cff373032cf0cb3f32
noncomputable def c1883trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1883trll c1883trlr
noncomputable def c1883trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cce0fc3b3f0ecc338330ecc0383c0ecf03b330e
noncomputable def c1883trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccf33330fccf3c33cff380c330f0cc3333
noncomputable def c1883trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1883trrl c1883trrr
noncomputable def c1883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1883trl c1883trr
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1883t⟩
theorem c1883tlll_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tlll.values = true := by
  decide +kernel
theorem c1883tllr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tllr.values = true := by
  decide +kernel
theorem c1883tll_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c1883tlll c1883tllr (by decide +kernel) c1883tlll_closed c1883tllr_closed
theorem c1883tlrl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tlrl.values = true := by
  decide +kernel
theorem c1883tlrr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tlrr.values = true := by
  decide +kernel
theorem c1883tlr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c1883tlrl c1883tlrr (by decide +kernel) c1883tlrl_closed c1883tlrr_closed
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c1883tll c1883tlr (by decide +kernel) c1883tll_closed c1883tlr_closed
theorem c1883trll_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trll.values = true := by
  decide +kernel
theorem c1883trlr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trlr.values = true := by
  decide +kernel
theorem c1883trl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1883trll c1883trlr (by decide +kernel) c1883trll_closed c1883trlr_closed
theorem c1883trrl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trrl.values = true := by
  decide +kernel
theorem c1883trrr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trrr.values = true := by
  decide +kernel
theorem c1883trr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1883trrl c1883trrr (by decide +kernel) c1883trrl_closed c1883trrr_closed
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1883trl c1883trr (by decide +kernel) c1883trl_closed c1883trr_closed
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 713021397
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3103cc40fcc303300ccc300c4fcf00cfc0f0f0000c030f00f3c03ff0
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc0f330ffc8300e00ccf30320fcc833cd03c3403cd03f3433f2
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 713029397
noncomputable def c1885tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccc30f30c0cc3ffc000cc033303cf03f3c0f0f0000c030f0033c0f3f0
noncomputable def c1885tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd33334c30d30034cc0d33c3400f100fc4c331300c4cc3133cc40ff1
noncomputable def c1885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c1885tll c1885tlr
noncomputable def c1885trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f32cfccb3332cf0c8333203cc83032cc0c8cfcd30f3433cd0ff343c32
noncomputable def c1885trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33330fccc3fce0f33833ce00ccc3c0e03c3b3ff2cf3cb33f20c03830ce
noncomputable def c1885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1885trl c1885trr
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1885t⟩
theorem c1885tll_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tll.values = true := by
  decide +kernel
theorem c1885tlr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tlr.values = true := by
  decide +kernel
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c1885tll c1885tlr (by decide +kernel) c1885tll_closed c1885tlr_closed
theorem c1885trl_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885trl.values = true := by
  decide +kernel
theorem c1885trr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885trr.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1885trl c1885trr (by decide +kernel) c1885trl_closed c1885trr_closed
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 713069397
noncomputable def c1886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40f1c3c703d03330cc00c0cf0f3c3031
noncomputable def c1886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf333038cce3ff7ffd30cbcce
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1886t⟩
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tl.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tr.values = true := by
  decide +kernel
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 713093397
noncomputable def c1887tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc40fcc300c400f103fc03ff0000c0f0f00cfc0c0cc
noncomputable def c1887tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc33ce0ff38333333ff7303230ff433fd03ff4300e
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1887t⟩
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tl.values = true := by
  decide +kernel
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tr.values = true := by
  decide +kernel
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 713101397
noncomputable def c1888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc73f13fc7cf1c3c4cf10fc703103330cc3fc003033c3cf0ffc00f1
noncomputable def c1888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccffcef338fce0ccfc0e30c8c0e3ff70fd0ff73fdfff4cce
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1888t⟩
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tl.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tr.values = true := by
  decide +kernel
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 713109397
noncomputable def c1889tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd30ff40ff1300c400f1303f43ff03033033f0000c0f0f003fc00fcc
noncomputable def c1889tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc0f330cf380fce0ff380ff20ffcb303203ff4cffd0cfc8300e
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1889t⟩
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tl.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tr.values = true := by
  decide +kernel
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 776965397
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33f038c32303833333c40f1c3c70cc00c00ccc0c7cf1
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 8520965397
noncomputable def c1891tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c73032300c4cc3133cc433cc33f30c0cc000c00c30333303fcc
noncomputable def c1891tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc0f0f0c0383c0e0ccccf3f2cffc8fcf2cfcc8f0f2ccfc8fff2
noncomputable def c1891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1891tl c1891tr
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1891t⟩
theorem c1891tl_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tl.values = true := by
  decide +kernel
theorem c1891tr_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tr.values = true := by
  decide +kernel
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1891tl c1891tr (by decide +kernel) c1891tl_closed c1891tr_closed
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 9800965397
noncomputable def c1892tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330320fcc8c031030c400f100f3033cc000c0c0cc033300fcc
noncomputable def c1892tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c03330cccc0f330cfc83ff23c3c83cf23f3c8300e
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1892t⟩
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892tl.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892tr.values = true := by
  decide +kernel
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 2184965397
noncomputable def c1893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c70cc00c30300333031
noncomputable def c1893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffccccf3f3cf333303bc0e0cccf33
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1893t⟩
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tl.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tr.values = true := by
  decide +kernel
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 3464965397
noncomputable def c1894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf33ccc333cccff3330c80f1c3c70cc00c00ccc0c4c0e
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1894t⟩
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  decide +kernel
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 8584965397
noncomputable def c1895tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc038c031003c730323c033f00c000c0000c0c030c0cc
noncomputable def c1895tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f0003c300f3c03c33330c0ccf033fc0ccf0f3
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c1895t⟩
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895tl.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895tr.values = true := by
  decide +kernel
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 11144965397
noncomputable def c1896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fcccc0ec3c4c32c0c403003330cc03c7c0e
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1896t⟩
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  decide +kernel
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 16264965397
noncomputable def c1897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8cf103c70f1f3c7cccc0c70cc00c00cc3333c31
noncomputable def c1897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff0fc33fccfff3333cf333f0383333ccfcf3
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1897t⟩
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tl.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tr.values = true := by
  decide +kernel
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 1032973397
noncomputable def c1898tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c403f133330c031003c70cf03033300f0000c30030033c00ccc
noncomputable def c1898tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccf33330f33b3cce00ccf300e0c33b303230034c30d0c03b30ce
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1898t⟩
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tl.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tr.values = true := by
  decide +kernel
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 1032981397
noncomputable def c1899tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x5cc81f41f40f203e27d07d03c48a81f41f40f203e21d07d03c88f88741f40f053207d07d03c00015f41974c000001d07d01400049f41954a0014c0001d0140000000000c0000007d02430088f680007405000177d065d30
noncomputable def c1899tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x88f88741f3d0522a07d07cf415cc80741f3d0522a01d07cf4114c80741f3d0603e21d07cf4180f8800073d040000419752150053107d0809400000000c501005300000140623da00000501000010243140623e20001cf41
noncomputable def c1899tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 602405620666428) c1899tll c1899tlr
noncomputable def c1899trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3e23c0000687800177d064c5600014000030385305000007023da1400001c0800057d024c0e0173107d0819400004197525d0122907d0819623e27d07cf415cc81f41f3d0603e27d07cf410000106555d2400127d064a75
noncomputable def c1899trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3203d07d07e2cf88f41f41f8b0173107d0660c048a41f419830053107d0660ca80f41f41f8b0001401d07cccf88f41f4227e0000107d0240ca80f41f4227e3203c01d089f8f88f0074227e3203d07d089f8f88f00741f6b
noncomputable def c1899tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184782385586814) c1899trl c1899trr
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91399001722689) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x7d07c741f7d06507d000741f4090001c0000), (unpackWindows 16 3 6 0x88f8a03e25cc80532048a8223da0005c00123e23cc80f2a03c05cc00530048a000140000), c1899t⟩
theorem c1899tll_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tll.values = true := by
  decide +kernel
theorem c1899tlr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tlr.values = true := by
  decide +kernel
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 602405620666428) c1899tll c1899tlr (by decide +kernel) c1899tll_closed c1899tlr_closed
theorem c1899trl_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899trl.values = true := by
  decide +kernel
theorem c1899trr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899trr.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184782385586814) c1899trl c1899trr (by decide +kernel) c1899trl_closed c1899trr_closed
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91399001722689) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1900M : Machine 4 := unpackMachine4 1032989397
noncomputable def c1900tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x553db86e0d3cdf1e1b834553c786e0d3cdf6e1b834f36c001e05154b0007814000000006000006e091800154001e0500001e1b814
noncomputable def c1900tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf36c0000a04b95436f9f0ce550dbe7c005500002812e5403be7c339500ef9f0ce54786e740b956e1b9d0ce55b86e740055436f9f0
noncomputable def c1900tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 795942697424) c1900tlll c1900tllr
noncomputable def c1900tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce73b7cf2a4002edf3ca90173b7cf2a4b9cedf3ca9017277cf2a4b9c9df3ca90000000ca04000412328101550dc389739c9df3ca9
noncomputable def c1900tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x154f00076c12e55b86e8f73956e1ba3df37c001db04b951e1ba3d2e730dcf2a739cc373ca9ce54001e8f73951e1ba3d
noncomputable def c1900tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24901008553) c1900tlrl c1900tlrr
noncomputable def c1900tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1463241671297) c1900tll c1900tlr
noncomputable def c1900trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb825439b628000382a58a0000e08002800050ece5403c39b73954370e6d553c786db07cdf6e1b6c1553db86db04aa28000382
noncomputable def c1900trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x339c80ef54e2ab9b86df0b2ae6e1b7c22e7203bd538aae1e1b7c2a79a0002c7b2aa0000b1ecab8001df0b2ae1e1b7c2
noncomputable def c1900trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1917300247326) c1900trll c1900trlr
noncomputable def c1900trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6f9b0dc3db9be680f0f6ea79a03c3dbb2aa00f0f6ece72786d538b9cee1b54e2e730dbd53b39cc36f54e2e72786d53b39cee1b54e
noncomputable def c1900trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32aa4370dfbcaa803c376dbe6c370dfba79b0dc37edbe680f0ddbcaa90dc3db80004370483000a03c36ae9e680f0ddb
noncomputable def c1900trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2879443636078) c1900trrl c1900trrr
noncomputable def c1900tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24900990286) c1900trl c1900trr
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4183061280449) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6e1b3c370dc0078436f01dfb8240038000), (unpackWindows 15 3 5 0xaa7bcdf67392e7202e554b79b6caa94f35be6e72a2e5402a80028000), c1900t⟩
theorem c1900tlll_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tlll.values = true := by
  decide +kernel
theorem c1900tllr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tllr.values = true := by
  decide +kernel
theorem c1900tll_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 795942697424) c1900tlll c1900tllr (by decide +kernel) c1900tlll_closed c1900tllr_closed
theorem c1900tlrl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tlrl.values = true := by
  decide +kernel
theorem c1900tlrr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tlrr.values = true := by
  decide +kernel
theorem c1900tlr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24901008553) c1900tlrl c1900tlrr (by decide +kernel) c1900tlrl_closed c1900tlrr_closed
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1463241671297) c1900tll c1900tlr (by decide +kernel) c1900tll_closed c1900tlr_closed
theorem c1900trll_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trll.values = true := by
  decide +kernel
theorem c1900trlr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trlr.values = true := by
  decide +kernel
theorem c1900trl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1917300247326) c1900trll c1900trlr (by decide +kernel) c1900trll_closed c1900trlr_closed
theorem c1900trrl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trrl.values = true := by
  decide +kernel
theorem c1900trrr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trrr.values = true := by
  decide +kernel
theorem c1900trr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2879443636078) c1900trrl c1900trrr (by decide +kernel) c1900trrl_closed c1900trrr_closed
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24900990286) c1900trl c1900trr (by decide +kernel) c1900trl_closed c1900trr_closed
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4183061280449) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 1033013397
noncomputable def c1901tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f30cccc30f30c0cccfcc00cf003333333000cc033300f0c000300c0c33030cf0c03f30
noncomputable def c1901tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd30c34cf0d30034c3f133fc4cc0d333c4c0f1033c4cf31330c4c331003c403f1
noncomputable def c1901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1901tll c1901tlr
noncomputable def c1901trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0e0c03b300eccfcb30f2cf3cb3ff2ccccb3032cf0c8c3cd03334cccd33f373f32
noncomputable def c1901trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f33ccccc3f3300ccf33cecff3833330f33830cecc3383f0e0cc3b330ecfc3b3cce
noncomputable def c1901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211982) c1901trl c1901trr
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1901t⟩
theorem c1901tll_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tll.values = true := by
  decide +kernel
theorem c1901tlr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tlr.values = true := by
  decide +kernel
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1901tll c1901tlr (by decide +kernel) c1901tll_closed c1901tlr_closed
theorem c1901trl_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901trl.values = true := by
  decide +kernel
theorem c1901trr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901trr.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211982) c1901trl c1901trr (by decide +kernel) c1901trl_closed c1901trr_closed
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 1033029397
noncomputable def c1902tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f30cccc30f30c0cc000c00cf0003300ccc
noncomputable def c1902tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c34c00d3303400f1330c4c33133cc403f1
noncomputable def c1902tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1902tll c1902tlr
noncomputable def c1902trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cb3f32cc3cb3c320c0cb30320f0cb3332
noncomputable def c1902trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc03330cccc30cecffc8300e0f0383cce
noncomputable def c1902tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1902trl c1902trr
noncomputable def c1902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c1902tl c1902tr
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1902t⟩
theorem c1902tll_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tll.values = true := by
  decide +kernel
theorem c1902tlr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tlr.values = true := by
  decide +kernel
theorem c1902tl_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1902tll c1902tlr (by decide +kernel) c1902tll_closed c1902tlr_closed
theorem c1902trl_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902trl.values = true := by
  decide +kernel
theorem c1902trr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902trr.values = true := by
  decide +kernel
theorem c1902tr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1902trl c1902trr (by decide +kernel) c1902trl_closed c1902trr_closed
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c1902tl c1902tr (by decide +kernel) c1902tl_closed c1902tr_closed
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 1033037397
noncomputable def c1903tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f30cccc30f30c0cc000c00cf0003300ccc
noncomputable def c1903tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c34c00d3303400f1330c4c33133cc403f1
noncomputable def c1903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1903tll c1903tlr
noncomputable def c1903trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcb3cf2ccfcb3f32cc0cb3c32ccccb30f2
noncomputable def c1903trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc03330cccc30330f03830ce0f3383c33
noncomputable def c1903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1903trl c1903trr
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1903t⟩
theorem c1903tll_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tll.values = true := by
  decide +kernel
theorem c1903tlr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tlr.values = true := by
  decide +kernel
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1903tll c1903tlr (by decide +kernel) c1903tll_closed c1903tlr_closed
theorem c1903trl_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903trl.values = true := by
  decide +kernel
theorem c1903trr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903trr.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1903trl c1903trr (by decide +kernel) c1903trl_closed c1903trr_closed
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 1033069397
noncomputable def c1904tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d30cf4c031003c403f103330c3cc000c00cf030330cfcc
noncomputable def c1904tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33330fccc30ce0f3380333ccfcb3ff2cc0cb30f2cf3c8300e
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1904t⟩
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tl.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tr.values = true := by
  decide +kernel
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 1033077397
noncomputable def c1905tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cf4cf3d003c403f1300f4c3cc33f30c0cc000c00cf003330c031
noncomputable def c1905tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f3cffcc3f33cc3cf3cf3cc0cc03330c03830ce0f3383333
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1905t⟩
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tl.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tr.values = true := by
  decide +kernel
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 1033093397
noncomputable def c1906tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc4c03d003c40ccc300c403f10ffc033f003fc00cf0000c030f00f3c0c0cc
noncomputable def c1906tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc33330cf3830ce0f3383fcecc0c80ffd33ff403fd303f4ccfd30ff4300e
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1906t⟩
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tl.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tr.values = true := by
  decide +kernel
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 1033109397
noncomputable def c1907tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf400f100fc4c03d0333003cc000c00cf030330c031
noncomputable def c1907tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf330f33803330cccc300ecc0c830f20f3c830ce
noncomputable def c1907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1907tl c1907tr
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1907t⟩
theorem c1907tl_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tl.values = true := by
  decide +kernel
theorem c1907tr_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tr.values = true := by
  decide +kernel
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1907tl c1907tr (by decide +kernel) c1907tl_closed c1907tr_closed
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 1033117397
noncomputable def c1908tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf400f100fc4c03d0333003cc000c00cf030330c031
noncomputable def c1908tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf30cccc0f330c3cc3ccecc0c8300e0c3380333
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1908t⟩
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tl.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tr.values = true := by
  decide +kernel
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 1096973397
noncomputable def c1909tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc0f3030ccc300cc0fc000c00c033003c300c
noncomputable def c1909tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc343f1cfc700dc3c4cf1c0c733103c7cf1
noncomputable def c1909tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1909tll c1909tlr
noncomputable def c1909trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e3c38cf23fc8c0ecf34c32c334ccdf334f32
noncomputable def c1909trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33c0ccc333338fce00cfc33
noncomputable def c1909tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1909trl c1909trr
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1909t⟩
theorem c1909tll_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tll.values = true := by
  decide +kernel
theorem c1909tlr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tlr.values = true := by
  decide +kernel
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1909tll c1909tlr (by decide +kernel) c1909tll_closed c1909tlr_closed
theorem c1909trl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909trl.values = true := by
  decide +kernel
theorem c1909trr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909trr.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1909trl c1909trr (by decide +kernel) c1909trl_closed c1909trr_closed
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 1096981397
noncomputable def c1910tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333100c70310cc43cc00c00ccc3333cc
noncomputable def c1910tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d003700d0c343f1c3c4cf1f3c73f1
noncomputable def c1910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1910tll c1910tlr
noncomputable def c1910trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8f3233c83cdc334ccdf3373cd
noncomputable def c1910trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccccef038f0efc38fce
noncomputable def c1910tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1910trl c1910trr
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1910t⟩
theorem c1910tll_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tll.values = true := by
  decide +kernel
theorem c1910tlr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tlr.values = true := by
  decide +kernel
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1910tll c1910tlr (by decide +kernel) c1910tll_closed c1910tlr_closed
theorem c1910trl_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910trl.values = true := by
  decide +kernel
theorem c1910trr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910trr.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1910trl c1910trr (by decide +kernel) c1910trl_closed c1910trr_closed
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 1096989397
noncomputable def c1911tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc40f1c0c73cc00c4331c3333f003330f000c00f00fc03cc
noncomputable def c1911tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd333730dc03430d0334ff1ffc43f133c7cf1cfc400d
noncomputable def c1911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1911tll c1911tlr
noncomputable def c1911trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303bc0e00383f23fcb00e03c83323cc80320f373cd30c8cf2
noncomputable def c1911trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccc3333f3bfceccccccef33bf0ecc38f0e03383ce
noncomputable def c1911tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1911trl c1911trr
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1911t⟩
theorem c1911tll_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tll.values = true := by
  decide +kernel
theorem c1911tlr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tlr.values = true := by
  decide +kernel
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1911tll c1911tlr (by decide +kernel) c1911tll_closed c1911tlr_closed
theorem c1911trl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911trl.values = true := by
  decide +kernel
theorem c1911trr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911trr.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1911trl c1911trr (by decide +kernel) c1911trl_closed c1911trr_closed
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 1097013397
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1300c400f1303c73330000c003300ccc0c0cc
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333330cc3b330e0cccc300e03334cccdcc0cb300e
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 1097029397
noncomputable def c1913tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1003c4c0f130cc4c031330c4cf3130f300ccc3333000cc000c00cf030330cfcc
noncomputable def c1913tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cb303230f340ccd33334cfcd33c34cc0d30c34cff100fc4c3f130034c0cd
noncomputable def c1913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1913tll c1913tlr
noncomputable def c1913trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03b3c0e0c03b33f2cffcb300ecc3c83f32cfcc83332cf0c80332ccccb3cf2
noncomputable def c1913trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f330cccf3fce00ccf3333cf33b30ce0f33b3f0eccc383f0e0c33b33ce
noncomputable def c1913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1913trl c1913trr
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1913t⟩
theorem c1913tll_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tll.values = true := by
  decide +kernel
theorem c1913tlr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tlr.values = true := by
  decide +kernel
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1913tll c1913tlr (by decide +kernel) c1913tll_closed c1913tlr_closed
theorem c1913trl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913trl.values = true := by
  decide +kernel
theorem c1913trr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913trr.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1913trl c1913trr (by decide +kernel) c1913trl_closed c1913trr_closed
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 1097037397
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33340cf1333c400f1000c0c0cc300c4c0f1
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccc03330cccc330ecc0c8300ecc03b330e
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 1097061397
noncomputable def c1915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf4f0f1fc3c4333d300c7c031000c0c0ccf033000f1
noncomputable def c1915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcccff00e0ccccf333ff3f73032033f43cfd3f3f4300e
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1915t⟩
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tl.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tr.values = true := by
  decide +kernel
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 1097069397
noncomputable def c1916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f733d03f73f133c7cf1c0f40f1c0c73310f3003003330cccf330f1
noncomputable def c1916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333cccfcefc38cce0ccfc0e3fc8c0e3ccbcfdcff4c3233c8f0e
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1916t⟩
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tl.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tr.values = true := by
  decide +kernel
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 1097093397
noncomputable def c1917tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4c031003c40ff103fc03ff0000c003f00cfc0c0cc
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33330c03833ce0ff38cffd333f4c3fd03ff73032
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1917t⟩
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917tl.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 1097101397
noncomputable def c1918tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c733103c70f10f333cc00c00ccc333031
noncomputable def c1918tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdccf40fdc3f7ff10fc73f13fc703d
noncomputable def c1918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1918tll c1918tlr
noncomputable def c1918trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf038cf23fc8c0efff4c320ff73fd3ff4f32
noncomputable def c1918trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccfcefc38ccef33bfce
noncomputable def c1918tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1918trl c1918trr
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1918t⟩
theorem c1918tll_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tll.values = true := by
  decide +kernel
theorem c1918tlr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tlr.values = true := by
  decide +kernel
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1918tll c1918tlr (by decide +kernel) c1918tll_closed c1918tlr_closed
theorem c1918trl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918trl.values = true := by
  decide +kernel
theorem c1918trr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918trr.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1918trl c1918trr (by decide +kernel) c1918trl_closed c1918trr_closed
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 1097109397
noncomputable def c1919tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4ccf1300c400f1303c4c3cc03f30c0cc000c00ff000f30cfcc
noncomputable def c1919tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c830f2333f4c3fd33ff4cf3d303f4c03d03fc4cff130cf40cfd
noncomputable def c1919tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1919tll c1919tlr
noncomputable def c1919trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc383f0e0c03b300e0cc3b33f20ffc803f20f3cb3cf20cfcb3ff2
noncomputable def c1919trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33cfccc3333ccccc0f33ccf383fcecc33b3cce0cf3b3fce
noncomputable def c1919tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c1919trl c1919trr
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1919t⟩
theorem c1919tll_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tll.values = true := by
  decide +kernel
theorem c1919tlr_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tlr.values = true := by
  decide +kernel
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1919tll c1919tlr (by decide +kernel) c1919tll_closed c1919tlr_closed
theorem c1919trl_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919trl.values = true := by
  decide +kernel
theorem c1919trr_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919trr.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c1919trl c1919trr (by decide +kernel) c1919trl_closed c1919trr_closed
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 1097117397
noncomputable def c1920tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40cfd333f4c3fd003c40ff1000c0c0cc300c4c0fd
noncomputable def c1920tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff300fcc33f303fcc3fcecc0c8300e0cf383333
noncomputable def c1920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1920tl c1920tr
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1920t⟩
theorem c1920tl_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920tl.values = true := by
  decide +kernel
theorem c1920tr_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920tr.values = true := by
  decide +kernel
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1920tl c1920tr (by decide +kernel) c1920tl_closed c1920tr_closed
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 1160973397
noncomputable def c1921tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f13003700f1303c403f130330c031000c30030003c000f1
noncomputable def c1921tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccf0cce333383333cc03830cec0c3730320c0380cce
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1921t⟩
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tl.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tr.values = true := by
  decide +kernel
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 1160981397
noncomputable def c1922t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333cc0c8300e0333800f1000c0c0cc300c4030d
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1922t⟩
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922t.values = true := by
  decide +kernel
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 1160989397
noncomputable def c1923tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x869c00000501005200000140662dc000005010004801cd564000213a365f206a684e8d97c81a992007355900005ce8d97c8000103a365f206a640e8d97c8262dc0001ce140000000000c0001480001ce1421a7000073851a9973a365f20
noncomputable def c1923tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x86a68d97d0859972073a3699400008d97d0859902073a3699486a68d97d05d0102073a3699405c81ce8da6521a987355852486a68d97d741000007355852486a60001cb3902120000768d668480001da3500002365f5d0400008d97d05d
noncomputable def c1923tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c1923tll c1923tlr
noncomputable def c1923trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x264081ce8d96a6a68401cd215804081ce8d96a99290000734e886a61ce8d22e01290000734e80021007348566a62c0000707800050000080e0000073a34858b705000007026a64801ce923452050000070269c1400001c0a121a00001c1e
noncomputable def c1923trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x5c86801ce8dce121a0073a3736a62c01ce8dcd721a0073a68e0001401ce8c8d021a0073a3736a65ce8d921f9a9903a36487e0005ce8d921fa68481ce8d96a9972073a365a808481ce8d96a00040e8d921f9021a0073a68e
noncomputable def c1923tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6357036620138) c1923trl c1923trr
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 77316990093) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x1ce8ce8d90073801cd0001c0000), (unpackWindows 24 3 6 0x21a99a9a100084869c98b72121a5c869021a6a65c00176a64800126a64000106a62e68480212265c8017226408010200148000140000), c1923t⟩
theorem c1923tll_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tll.values = true := by
  decide +kernel
theorem c1923tlr_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tlr.values = true := by
  decide +kernel
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c1923tll c1923tlr (by decide +kernel) c1923tll_closed c1923tlr_closed
theorem c1923trl_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923trl.values = true := by
  decide +kernel
theorem c1923trr_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923trr.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6357036620138) c1923trl c1923trr (by decide +kernel) c1923trl_closed c1923trr_closed
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 77316990093) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 1161013397
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30d03c34cf31330c4c331003c4c3cc33f30c0cc000c00c3033330c031
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc3f330c0383c0e0333b3cf2ccfcb3f32cf0cb3332cc3cb3ff2
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 1161029397
noncomputable def c1925tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c4c33130f30cfcc300c4c0cc0333003f0000c000f000330cccc
noncomputable def c1925tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33334c3cd03c34cf0d30334cc0d00c340ff1003c403f130034c30d
noncomputable def c1925tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1925tll c1925tlr
noncomputable def c1925trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cb3cf20fccb3f32cc3cb3c320ccc80c320c0cb30320f0cb3332
noncomputable def c1925trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33330fccc33ce0ff3803330c3380ccecffc8300e0f0383cce
noncomputable def c1925tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1925trl c1925trr
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1925t⟩
theorem c1925tll_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tll.values = true := by
  decide +kernel
theorem c1925tlr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tlr.values = true := by
  decide +kernel
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1925tll c1925tlr (by decide +kernel) c1925tll_closed c1925tlr_closed
theorem c1925trl_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925trl.values = true := by
  decide +kernel
theorem c1925trr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925trr.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1925trl c1925trr (by decide +kernel) c1925trl_closed c1925trr_closed
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 1161037397
noncomputable def c1926tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c4cfcc300c4cccc000c003f030330c3cc
noncomputable def c1926tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34c0cd33334030d33cc400f103fc40f0d
noncomputable def c1926tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1926tll c1926tlr
noncomputable def c1926trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfcb30f2cf3cb3f32cc0cb3c32cccc800f2
noncomputable def c1926trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc0c330cccc33ce0c0383c0e033383fce
noncomputable def c1926tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1926trl c1926trr
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1926t⟩
theorem c1926tll_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tll.values = true := by
  decide +kernel
theorem c1926tlr_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tlr.values = true := by
  decide +kernel
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1926tll c1926tlr (by decide +kernel) c1926tll_closed c1926tlr_closed
theorem c1926trl_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926trl.values = true := by
  decide +kernel
theorem c1926trr_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926trr.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1926trl c1926trr (by decide +kernel) c1926trl_closed c1926trr_closed
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 1161061397
noncomputable def c1927tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cf4c33d0c3c730f100cf7c031003c7c0cc000c0c0cc300c700f1
noncomputable def c1927tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333333cccc3ccecf3383333c3338ccce0c038f00e0333bccce
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c1927t⟩
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tl.values = true := by
  decide +kernel
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tr.values = true := by
  decide +kernel
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 1161069397
noncomputable def c1928tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1b38ca07cbb0000a9d01500000a040086f2d974afa1bcb65d00000003281002003b65d00544b79954f2ed2de65500540007714000000006000004b67180f2ec001e552be800ed974
noncomputable def c1928tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x365b382000a0001038a8280003820021bccbbb6be86f32eed5daa0000e0bcbb365bae5002003bbbb515f6f2d5c9457c03b5726d5f00ed5c9b57dbcb5726be800f2eed
noncomputable def c1928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22605576861) c1928tll c1928tlr
noncomputable def c1928trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a2a76cbdb976a9db2f6e043b2de5b2810e80076baf43a001db2bd0ecb796caaf96001ecd915f665b82eb57d996e0b915f1e5b82e0000776e058000665b816b57c796e0babe5cb79b36
noncomputable def c1928trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2be580f2ddbaf97bccb76d15f65b2dc3b57c76cb70c00065b2dc3b57d96cb70c002ef32da3000076cb70d76ab65bcfa5dab96cbdb8a8ab65bcfa000a03bb68d15f1db2dc3
noncomputable def c1928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724479717230) c1928trl c1928trr
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 750154766) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6cb72de779965b23b6403c80776f2d01db2d9c0038000), (unpackWindows 11 3 5 0x16af915f79765daa5456be80010af9602a00028000), c1928t⟩
theorem c1928tll_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tll.values = true := by
  decide +kernel
theorem c1928tlr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tlr.values = true := by
  decide +kernel
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22605576861) c1928tll c1928tlr (by decide +kernel) c1928tll_closed c1928tlr_closed
theorem c1928trl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trl.values = true := by
  decide +kernel
theorem c1928trr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trr.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724479717230) c1928trl c1928trr (by decide +kernel) c1928trl_closed c1928trr_closed
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 750154766) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 1161093397
noncomputable def c1929tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f4033d00fc4c031003c40ff10ffc033f003fc00cf0000c030f00f3c0c0cc
noncomputable def c1929tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3833330f33830ce0333833cecc0c80ffd33ff403fd303f4ccfd30ff4300e
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1929t⟩
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tl.values = true := by
  decide +kernel
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tr.values = true := by
  decide +kernel
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 1161101397
noncomputable def c1930tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033d033c4ccf100cf400f1000c0c0cc300c4c0f1
noncomputable def c1930tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccccccce0cccf330e0c03b300e0cc380cce
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1930t⟩
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tl.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tr.values = true := by
  decide +kernel
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 1161109397
noncomputable def c1931tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd333f40ff100cf40f3d03f30c031000c003f03033000f1
noncomputable def c1931tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333303ccc0cce0cf383fce0cfc83ff233ff73032033c8300e
noncomputable def c1931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1931tl c1931tr
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1931t⟩
theorem c1931tl_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tl.values = true := by
  decide +kernel
theorem c1931tr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tr.values = true := by
  decide +kernel
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1931tl c1931tr (by decide +kernel) c1931tl_closed c1931tr_closed
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 1161117397
noncomputable def c1932tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffd33ff403fd303f4ccfd30ff400f103fc4c0cc000c00ff0300c4033d
noncomputable def c1932tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff30cccc0cf30cfcc33ce03f38300e00fc80ff2033383fce
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1932t⟩
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tl.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tr.values = true := by
  decide +kernel
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 2504965397
noncomputable def c1933tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0cb3c3233cc4cc3130cc400f133f30cccc30f300f0c000c0030c30330c031
noncomputable def c1933tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc0ccf003cc33330fccc03f30f03b3ff20c03b3cf2cfccb30f2ccfc80c33
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1933t⟩
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tl.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tr.values = true := by
  decide +kernel
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 5064965397
noncomputable def c1934t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf0c038030e0cccc00f1000c0c0cc300c73032
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1934t⟩
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934t.values = true := by
  decide +kernel
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 10184965397
noncomputable def c1935t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c03f303fcc0f330c0383333033cc30f2003c73032300c400303033003cc00cc43cf2
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1935t⟩
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935t.values = true := by
  decide +kernel
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 17864965397
noncomputable def c1936t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fcccff0cccc330eccc3b33330c038c0f1cc0c8c031000c0c0cc003c7300e
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1936t⟩
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936t.values = true := by
  decide +kernel
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 10248997437
noncomputable def c1937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b00fc3c4ccd30cb0fcc0c4c3c00c3c3003f00f1
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1937t⟩
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  decide +kernel
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 23048997437
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc3ff0cfcf3f03fcf0f00fc00c3c3030f30fc
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccf2f3c8c0e3337ccdc0c40f1c3c4c32
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 2569037437
noncomputable def c1939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3cc32c3c4ccd303b0fcc0c4c3c00c3c3003f00f1
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1939t⟩
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  decide +kernel
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 15369037437
noncomputable def c1940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c40fc00c3c3030f30fc
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc0e3337ccd30cbc0e
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1940t⟩
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tl.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 16649037437
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffcf3f03fccff00fcc3f0c3c00c3c30f0f0cfc
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f303833fccfcc3233c8ccd03c70f1f337cf2
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 21769037437
noncomputable def c1942tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c73cf1303c7c0f1033c7c0fc300c7303c000c0f030303f000f1
noncomputable def c1942tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cffc33f3cc3bf30e00cfc300ecc03b30cdff3c430cdcc0c8330e
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1942t⟩
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tl.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tr.values = true := by
  decide +kernel
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 3849077437
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cfd00c703103c4c3c03f0cf000c3c30f3c30fc
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00e303bc0ffff70320ff73fd3ff4c32
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 1289117437
noncomputable def c1944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3cc32c3c4cfd303b0fcc0c4c3c00c3c3003f00f1
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1944t⟩
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  decide +kernel
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 14089117437
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3031c3f0cfcf3f3c3c00c3c3030f00fc
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcc32c3c4cfdf3f4c0e
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 15369117437
noncomputable def c1946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffcc32c3c4cfd303b0fcc0c4c3c00c3c3003f00f1
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1946t⟩
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  decide +kernel
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 200997457
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f103f30fc00c00f0c3c3031
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cccef33800300c8c32ffc700d3034c0e
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 520997457
noncomputable def c1948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc0d30c8c0ec0c40f100c00fcc3f30f1
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1948t⟩
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  decide +kernel
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 21769037457
noncomputable def c1949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f3038c0d30cbc0e33c40f1c3c70fc00c00fcc0c7cf1
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1949t⟩
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  decide +kernel
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 3848973497
noncomputable def c1950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e303f0320f373cd30cb03103c40fc00c0cf0c3f30f1
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1950t⟩
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  decide +kernel
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 3848997497
noncomputable def c1951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc0e303cc32cf37032003b0f1c0c40f1c3f003033c00fc00c43cd
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1951t⟩
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  decide +kernel
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 3849013497
noncomputable def c1952tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa88caeeba08a22ebbae80002caeeba0000aebbae80a88aaeeba08a22abbae80a88baeeba08a227caae800029f2aba02a227caae800003aee180000000006000002aee1800150001da50002aaeeba0
noncomputable def c1952tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5465578b9015003e54d511400f95354450000247400065577150001775dc5511400f98a90000000ca062868007cd001500000a0511400076c42a22004ae822888012ba02a1a001f3400005dc3281
noncomputable def c1952tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2373182221216) c1952tll c1952tlr
noncomputable def c1952trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800040e8a220000e090da00003824450000232405402577454450095dd14a8280003820151775dd1405465577454451955dd1405402578b90151775e2e51145dd78b94450095e2e51145dd7745
noncomputable def c1952trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22868000a1f8a22001d198a868000a1f2a220049178a88caee45e8a232bb917a288801245e2a22ebb9178a88aaee45e8a22abb9178a889f2a45e000aebb9038002caee40e8a227ca917a288baee45e
noncomputable def c1952tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 716104718) c1952trl c1952trr
noncomputable def c1952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1173706078393) c1952tl c1952tr
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x3e412bddd7caae004a5773aee55dc7ca80038000), (unpackWindows 8 3 5 0x8a225446286950d445002a00028000), c1952t⟩
theorem c1952tll_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tll.values = true := by
  decide +kernel
theorem c1952tlr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tlr.values = true := by
  decide +kernel
theorem c1952tl_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2373182221216) c1952tll c1952tlr (by decide +kernel) c1952tll_closed c1952tlr_closed
theorem c1952trl_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952trl.values = true := by
  decide +kernel
theorem c1952trr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952trr.values = true := by
  decide +kernel
theorem c1952tr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 716104718) c1952trl c1952trr (by decide +kernel) c1952trl_closed c1952trr_closed
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1173706078393) c1952tl c1952tr (by decide +kernel) c1952tl_closed c1952tr_closed
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 3849053497
noncomputable def c1953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcc0c40fc00c0cf0f3c30fc
noncomputable def c1953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30c8c0e303fffd0ff73fd3ff7032
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1953t⟩
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tl.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tr.values = true := by
  decide +kernel
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 3849077497
noncomputable def c1954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cc0e303cc32cff7032c03b0f1c0c40f1c3f003033c00fc00c43fd
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1954t⟩
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  decide +kernel
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 5640965497
noncomputable def c1955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc32303b003c0c40f100c00fcc3f30f1
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1955t⟩
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  decide +kernel
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 8969013497
noncomputable def c1956tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f1033c4c0fc300c400f100cc03330000c03030cc0c33330
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330ecc03c300ecc038330e03334cccd3003400cd303373032
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1956t⟩
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tl.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 11912965497
noncomputable def c1957t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03c300e0c00cc00f300c400f1000c0003c303f33032
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1957t⟩
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957t.values = true := by
  decide +kernel
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1958M : Machine 4 := unpackMachine4 14089021497
noncomputable def c1958tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xada80038e0036a01c63800dac6388a8036b88e22a00028f136dc0001854da500004713694000000006010da80001800150001da500da8e388a8
noncomputable def c1958tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15001e14d4000614e28100011c29c540028f0aba101500000a040000003281036b18c63800dae2318e0036b1c46380000470a281
noncomputable def c1958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58668030176) c1958tll c1958tlr
noncomputable def c1958trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001038006e231c55001b1c47154a828000382015a01c71540068e31c55000118e14d400062385352a1a000f154006c631c55
noncomputable def c1958trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1b88e2b3c0568078acf001a38e2b3c006c638acf000b1c2a6e8a868000a9f000a38e26a8002c6389aa000b88e26a8006c70aacf
noncomputable def c1958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24562338218) c1958trl c1958trr
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685999413) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc47118e071c00788e2388c63188e3100e31c280018000), (unpackWindows 6 3 5 0xa8680ad001a02a00028000), c1958t⟩
theorem c1958tll_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tll.values = true := by
  decide +kernel
theorem c1958tlr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tlr.values = true := by
  decide +kernel
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58668030176) c1958tll c1958tlr (by decide +kernel) c1958tll_closed c1958tlr_closed
theorem c1958trl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958trl.values = true := by
  decide +kernel
theorem c1958trr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958trr.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24562338218) c1958trl c1958trr (by decide +kernel) c1958trl_closed c1958trr_closed
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685999413) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 14089029497
noncomputable def c1959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e30fcc0e3334c320c3b03103c40fc00c3c30c3f30f1
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1959t⟩
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  decide +kernel
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 14089101497
noncomputable def c1960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc703dcfc7cf10fc4ff1c3c703103c40fc00c3c30c3f0cf1
noncomputable def c1960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff38c3ff33bc0e3338fce30c8ffdfff43fd33f7cfdcff4c0e
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1960t⟩
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tl.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tr.values = true := by
  decide +kernel
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 14089109497
noncomputable def c1961tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x192630d7863745592435e18dd000110d7863748e3740003557098dd0000d55c4637400035570045d85f4d56c0001435e17ca0014a0001d1140000136e14450a45d000003000000000000c01d54d0000030000001f4c70c01925d0000d55c
noncomputable def c1961tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x14a44000395d4528e0000d79545d54000394d4014a85f4db1d25d54000394d637550000e5350000131c31404014a00000501000000003140638e30d7863742638c35e18dd118e30d7863747556435e125f000005e17d315
noncomputable def c1961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4823474266996) c1961tll c1961tlr
noncomputable def c1961trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1925d00394e568e37400d784e8014a00394e462637400d784e9925d0035e13a0117400d784e918dd0035e13a00015f4db84a8000500000a0e00015f4c7283852850000070245d3800035e56374e0000d7950000217d31c08014a0035e13a
noncomputable def c1961trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x8e38c00d7761c00117d36dd872638c00d7761d92630035dd870118c00d7761d18e30035dd8745d55785f653e375500000d0f14a440000747e38dd00394e562637400e5395918dd00394e5625d540000343d56490035dd87
noncomputable def c1961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4797482225238) c1961trl c1961trr
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 166361263298453) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0xd785785f7d36c00d785f4df4c70000c0000), (unpackWindows 20 3 6 0x8e38d18e32638c04636498e38dd4637498dd01175925d75566375545d54975514a440011005295649000140000), c1961t⟩
theorem c1961tll_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tll.values = true := by
  decide +kernel
theorem c1961tlr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tlr.values = true := by
  decide +kernel
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4823474266996) c1961tll c1961tlr (by decide +kernel) c1961tll_closed c1961tlr_closed
theorem c1961trl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trl.values = true := by
  decide +kernel
theorem c1961trr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trr.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4797482225238) c1961trl c1961trr (by decide +kernel) c1961trl_closed c1961trr_closed
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 166361263298453) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 14089117497
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f3f303103c70fc00c3c3003f0cfc
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcc3ff3f4c32303bc3f
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 21769013497
noncomputable def c1963tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1300c400f1303c73330000c003300ccc0c0fc
noncomputable def c1963tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303fcc038330eccc3b3032303340ccd33334300e
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1963t⟩
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963tl.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963tr.values = true := by
  decide +kernel
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 23049013497
noncomputable def c1964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0cec338c0e0034c32f038cf103c70f1c3f0030c0c00fcc0c7cf1
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1964t⟩
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  decide +kernel
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 24392965497
noncomputable def c1965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f0c3c3cf0cc3f30c80f1c3c70fc00c00fcc0c4c0e
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1965t⟩
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  decide +kernel
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 24712965497
noncomputable def c1966t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303fc300e0cf0f303f300c400f1000c00f3c303f33032
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1966t⟩
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 2) c1966t.values = true := by
  decide +kernel
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 25032965497
noncomputable def c1967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e0fcf0f1c0c40f130cbcfc3ff30fc00c00fc33f3ffc
noncomputable def c1967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcc3f3fcfff3f0fccff
noncomputable def c1967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1967tl c1967tr
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1967t⟩
theorem c1967tl_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tl.values = true := by
  decide +kernel
theorem c1967tr_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tr.values = true := by
  decide +kernel
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1967tl c1967tr (by decide +kernel) c1967tl_closed c1967tr_closed
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 1288997537
noncomputable def c1968tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc70ff1300c400f1c03c733f0003f303f0000c003f00cfc0c0fc
noncomputable def c1968tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfc0f3c33ceccf3b000f33f373032303340fcdc3f34300e
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1968t⟩
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tl.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tr.values = true := by
  decide +kernel
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 2568997537
noncomputable def c1969tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f0c0fc3cfc3f3f0003f3c3f00cfc303f0000c003f030fc333f0
noncomputable def c1969tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc7fff1f3fc43ff1cffc40ff1c3fc400f1000c4c031c03c4cff1
noncomputable def c1969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246012) c1969tll c1969tlr
noncomputable def c1969trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff3430320ff373fcd3ff370fcd33f37c0cdc0334c0cd03f37cfcd
noncomputable def c1969trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cff0f3f000f00f3f03cf3cf3bf3ce0c03833ceccf38000f
noncomputable def c1969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1969trl c1969trr
noncomputable def c1969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1969tl c1969tr
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1969t⟩
theorem c1969tll_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tll.values = true := by
  decide +kernel
theorem c1969tlr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tlr.values = true := by
  decide +kernel
theorem c1969tl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246012) c1969tll c1969tlr (by decide +kernel) c1969tll_closed c1969tlr_closed
theorem c1969trl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trl.values = true := by
  decide +kernel
theorem c1969trr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trr.values = true := by
  decide +kernel
theorem c1969tr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1969trl c1969trr (by decide +kernel) c1969trl_closed c1969trr_closed
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1969tl c1969tr (by decide +kernel) c1969tl_closed c1969tr_closed
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 8968997537
noncomputable def c1970tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f340ff130334cf3130cc40f31003c4cffc30ff00ffc0ffc000300cfc00ff0303f0c031
noncomputable def c1970tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f3f03cf03f3f00cf0ff3b000f00f3c300e0ffcb3ff20cfc8cfcdcc0cb30f2ccfc833ce
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1970t⟩
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tl.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tr.values = true := by
  decide +kernel
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 14088997537
noncomputable def c1971tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc033f0ccfc0f3f0c0fc0c3f0000c0303000fc3c3f0
noncomputable def c1971tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3ffc3fff00c0f03ff0c3fc0cff0f3fc33ff0
noncomputable def c1971tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c1971tlll c1971tllr
noncomputable def c1971tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccff0c3fcf0ff033fccc3f003fc303f3c0fc0c3f303fc
noncomputable def c1971tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1300c400f1c03c43ffcc3ff0cffcf3ff33ffc
noncomputable def c1971tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1971tlrl c1971tlrr
noncomputable def c1971tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c1971tll c1971tlr
noncomputable def c1971trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033400cdc0334c0cdcffc4fff133fc7cff10ffc7fff1
noncomputable def c1971trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcd0ff373fcd3ff34cfcdf0f340fcdc3f37cfcd
noncomputable def c1971trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1971trll c1971trlr
noncomputable def c1971trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fce3ff3bffce3cf3bf3ce0c03833ceccf383fce
noncomputable def c1971trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfff03fff0fff33ffcc3ffc03fc03ffc0fffc3ff
noncomputable def c1971trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196671) c1971trrl c1971trrr
noncomputable def c1971tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1971trl c1971trr
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1971t⟩
theorem c1971tlll_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tlll.values = true := by
  decide +kernel
theorem c1971tllr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tllr.values = true := by
  decide +kernel
theorem c1971tll_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c1971tlll c1971tllr (by decide +kernel) c1971tlll_closed c1971tllr_closed
theorem c1971tlrl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tlrl.values = true := by
  decide +kernel
theorem c1971tlrr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tlrr.values = true := by
  decide +kernel
theorem c1971tlr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1971tlrl c1971tlrr (by decide +kernel) c1971tlrl_closed c1971tlrr_closed
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c1971tll c1971tlr (by decide +kernel) c1971tll_closed c1971tlr_closed
theorem c1971trll_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trll.values = true := by
  decide +kernel
theorem c1971trlr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trlr.values = true := by
  decide +kernel
theorem c1971trl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1971trll c1971trlr (by decide +kernel) c1971trll_closed c1971trlr_closed
theorem c1971trrl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trrl.values = true := by
  decide +kernel
theorem c1971trrr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trrr.values = true := by
  decide +kernel
theorem c1971trr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196671) c1971trrl c1971trrr (by decide +kernel) c1971trrl_closed c1971trrr_closed
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1971trl c1971trr (by decide +kernel) c1971trl_closed c1971trr_closed
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 21768997537
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30334c0f103fc4cff1303f0c031000c033f0ccfc000f1
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303ffccf3b003f00fff300e33f3730320c03833ce
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 23048997537
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfcdcc0c8c3cd03fc4c0cd03f34c0fc300c40ff0000c033f00ffc000f1
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff0fffc03fc03ffc0ffc33ce0ff38cff230fc80ff20c03b003f
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 137037537
noncomputable def c1974tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f34c3cd03f34c00d03fc4cff13033403f1003c4c0f1303f000300cfc333f0300c4c3f1
noncomputable def c1974tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0303c0c3f030cc0c3003cc00f33030ff3833ceccf3830ce0c03b300ecc33b3fce
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1974t⟩
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tl.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tr.values = true := by
  decide +kernel
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 201037537
noncomputable def c1975tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f34cfcd03fc4c0cd30f34c0fc300c40ff0000c033f00ffc000f1
noncomputable def c1975tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf030fc0c33ce0ff38330303fc8cff2303c803f230fc8300e
noncomputable def c1975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1975tl c1975tr
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1975t⟩
theorem c1975tl_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tl.values = true := by
  decide +kernel
theorem c1975tr_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tr.values = true := by
  decide +kernel
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1975tl c1975tr (by decide +kernel) c1975tl_closed c1975tr_closed
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 393037537
noncomputable def c1976tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc4cffc300c4cc310ffc0c0fc000c00c300cfc0ccfc
noncomputable def c1976tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03cffc8300e0f03b3f3203f373032cf0cb33f2
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1976t⟩
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tl.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tr.values = true := by
  decide +kernel
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 457037537
noncomputable def c1977tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffc000c40cfc333f0c3fc0ffc000fc000c003f00cfc0c0fc
noncomputable def c1977tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f340c0d30334cccd33cc400f1030c4cc3130cc40ff1
noncomputable def c1977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1977tll c1977tlr
noncomputable def c1977trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cb33320fccb3f320f0cb3c3233f343032cc0c83332
noncomputable def c1977trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c00030cc0c0f030f03833ceccfcb3ff20c0383fce
noncomputable def c1977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1977trl c1977trr
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1977t⟩
theorem c1977tll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tll.values = true := by
  decide +kernel
theorem c1977tlr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlr.values = true := by
  decide +kernel
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1977tll c1977tlr (by decide +kernel) c1977tll_closed c1977tlr_closed
theorem c1977trl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trl.values = true := by
  decide +kernel
theorem c1977trr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trr.values = true := by
  decide +kernel
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1977trl c1977trr (by decide +kernel) c1977trl_closed c1977trr_closed
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 521037537
noncomputable def c1978tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c4cffc000c4c3fc333f003fc03ff0c0fc0ffc000fc0cfc00030003c003f003fc00cfc
noncomputable def c1978tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cd30334cccd30c34c00d33034cf0d00fc4cf31003c4c331330c4033103cc40ff1
noncomputable def c1978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c1978tll c1978tlr
noncomputable def c1978trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f20f3cb3cf20c3c83f32cfccb30f20ccc83c32cf0cb303233f343032030cb3332
noncomputable def c1978trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f030cc0c0f030c00c33ce0ff383c030c3380c0e0f038000e0ffcb3ff20c0383cce
noncomputable def c1978tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1978trl c1978trr
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1978t⟩
theorem c1978tll_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tll.values = true := by
  decide +kernel
theorem c1978tlr_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tlr.values = true := by
  decide +kernel
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c1978tll c1978tlr (by decide +kernel) c1978tll_closed c1978tlr_closed
theorem c1978trl_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978trl.values = true := by
  decide +kernel
theorem c1978trr_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978trr.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1978trl c1978trr (by decide +kernel) c1978trl_closed c1978trr_closed
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 585037537
noncomputable def c1979tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c031330c4cf31303f0ccfc000c033f00ffc0cffc
noncomputable def c1979tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c3c0e0000c0c03ccfcb3ff2cc0cb3c32cfcc8300e
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1979t⟩
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tl.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tr.values = true := by
  decide +kernel
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 713037537
noncomputable def c1980t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc0fcdcc0c8300e303f0c031000c033f00ffc000f1
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1980t⟩
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 2) c1980t.values = true := by
  decide +kernel
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 841037537
noncomputable def c1981tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cd03f340ff1300c400f13033433fc03ff00ff0000c033f0303f03ffc
noncomputable def c1981tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc3f330cf383fce0cccc3ff23ffc833f2cc0c8f0f23cfc8300e
noncomputable def c1981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1981tl c1981tr
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1981t⟩
theorem c1981tl_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981tl.values = true := by
  decide +kernel
theorem c1981tr_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981tr.values = true := by
  decide +kernel
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1981tl c1981tr (by decide +kernel) c1981tl_closed c1981tr_closed
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 1033037537
noncomputable def c1982tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fc33ff0c0fc033f0ccfc0cfc03ff0000c00cf000fc000fc
noncomputable def c1982tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0d30334c00d33034c30d003c403f1330c4c33133cc40ff1
noncomputable def c1982tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1982tll c1982tlr
noncomputable def c1982trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f2cffcb3f32cc3cb3cf2cc0cb3c3230f340fcd33f373332
noncomputable def c1982trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc3c330cccc0f330cf383fce0f03830ce0f3383033
noncomputable def c1982tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1982trl c1982trr
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1982t⟩
theorem c1982tll_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tll.values = true := by
  decide +kernel
theorem c1982tlr_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tlr.values = true := by
  decide +kernel
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1982tll c1982tlr (by decide +kernel) c1982tll_closed c1982tlr_closed
theorem c1982trl_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982trl.values = true := by
  decide +kernel
theorem c1982trr_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982trr.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1982trl c1982trr (by decide +kernel) c1982trl_closed c1982trr_closed
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 1097037537
noncomputable def c1983tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f133cc400f1330c4cffc300c4c331333f33ff0303f333f0000c033f00ffc0c3fc
noncomputable def c1983tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f34cfcd33334c0cd03334c3cd33c34cc0d30c34cff1333c4c3f13003400cd
noncomputable def c1983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1983tll c1983tlr
noncomputable def c1983trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc383f0ecf03b300e0f038330ecffcb3cf2ccfcb3f32cf0cb3332cc3c8300e
noncomputable def c1983trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f33ccccc03330cccc0f330f0cc3033cc0cf33cecc33b3ccecff3b3c33
noncomputable def c1983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c1983trl c1983trr
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1983t⟩
theorem c1983tll_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tll.values = true := by
  decide +kernel
theorem c1983tlr_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tlr.values = true := by
  decide +kernel
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1983tll c1983tlr (by decide +kernel) c1983tll_closed c1983tlr_closed
theorem c1983trl_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983trl.values = true := by
  decide +kernel
theorem c1983trr_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983trr.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c1983trl c1983trr (by decide +kernel) c1983trl_closed c1983trr_closed
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 1161037537
noncomputable def c1984tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c4c3fc33ff0c0310ffc0c0fc000c003f00cfc0ccfc
noncomputable def c1984tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd30334cccd30f34030d33cc400f103fc40f0d
noncomputable def c1984tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1984tll c1984tlr
noncomputable def c1984trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f2cc3c80cf2cf3cb3f32cc0cb3c32cccc800f2
noncomputable def c1984trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33030cc333303ccc33ce0c0383c0e033383fce
noncomputable def c1984tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1984trl c1984trr
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1984t⟩
theorem c1984tll_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984tll.values = true := by
  decide +kernel
theorem c1984tlr_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984tlr.values = true := by
  decide +kernel
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1984tll c1984tlr (by decide +kernel) c1984tll_closed c1984tlr_closed
theorem c1984trl_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984trl.values = true := by
  decide +kernel
theorem c1984trr_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984trr.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1984trl c1984trr (by decide +kernel) c1984trl_closed c1984trr_closed
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 1225037537
noncomputable def c1985t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff30c0380f33033cc00f103f34c0fc000c033f0300c73032
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1985t⟩
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985t.values = true := by
  decide +kernel
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 1289077537
noncomputable def c1986t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf03ff730320c038c031000c033f0303f000f1
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1986t⟩
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986t.values = true := by
  decide +kernel
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 2569077537
noncomputable def c1987t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3f33cf0c038cffdcc0cb300f303f4c031003c733f0000c033f0303f00ffd
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1987t⟩
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987t.values = true := by
  decide +kernel
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 14089077537
noncomputable def c1988tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fc0c3f03ff0cffc0f03c0cfc333f0000c0f030fc0c00ff0
noncomputable def c1988tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ffc3fff00ffc33ff03ffc0cff333fc3c3f003fc30ff0f3fc
noncomputable def c1988tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c1988tll c1988tlr
noncomputable def c1988trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffdcc0cbf0fd30ff40ffd0c3f730fd003c40ff1303f4f0fd
noncomputable def c1988trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfffc33ffccffc3fff3c0fff03f0cf383fcecc0ff30ff
noncomputable def c1988tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1988trl c1988trr
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1988t⟩
theorem c1988tll_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tll.values = true := by
  decide +kernel
theorem c1988tlr_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tlr.values = true := by
  decide +kernel
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c1988tll c1988tlr (by decide +kernel) c1988tll_closed c1988tlr_closed
theorem c1988trl_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988trl.values = true := by
  decide +kernel
theorem c1988trr_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988trr.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1988trl c1988trr (by decide +kernel) c1988trl_closed c1988trr_closed
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 15369077537
noncomputable def c1989tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x435fbaeead00546ebbab404d7baeead16d79e3bab404d678eead10d79e3bab47b5e78eead0009c775dac000a03c7280002d775ca05b6e001e250000000018000015dd460005400078947b6e001e250009d775dac
noncomputable def c1989tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x78e665400000032810001ba8ca056db80002816bda03c777005400002817b6e0000a040006ebbacc9adb5dd76f1af6d775dbc6bdb1dd76f1ed7eebbab42a1b1dd76f26b6c775dbc2a1b5dd76f26b680f1ddc
noncomputable def c1989tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569792441012) c1989tll c1989tlr
noncomputable def c1989trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6dca0000e09ed7eebb6d52a0a0000e090d7eebb6d50151baedb54135eebb6d55b5fbaedb556d79e3b6d504d678edb550d79e3b6d57b5e001db1413580076c5435e001db156d780076c5015078edb55ed79e3b6d5
noncomputable def c1989trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6bdb5dd5fbca86d7757ef9adb5dd5fbe6b6c7757ef6bda03c5fbca86c7757ef6bdb1dd5fbca8680f17ef00271dd579c009d7755e76bda0002e7c002c77540e000b5dd503a6b68000b9f002603c579e6b680f17ef
noncomputable def c1989tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c1989trl c1989trr
noncomputable def c1989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116103573) c1989tl c1989tr
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1baecf1dd7758eea03c40038000), (unpackWindows 13 3 5 0x3db75b6e004ded7adaf435ed7b66b6950d04d602a00028000), c1989t⟩
theorem c1989tll_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tll.values = true := by
  decide +kernel
theorem c1989tlr_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tlr.values = true := by
  decide +kernel
theorem c1989tl_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569792441012) c1989tll c1989tlr (by decide +kernel) c1989tll_closed c1989tlr_closed
theorem c1989trl_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989trl.values = true := by
  decide +kernel
theorem c1989trr_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989trr.values = true := by
  decide +kernel
theorem c1989tr_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c1989trl c1989trr (by decide +kernel) c1989trl_closed c1989trr_closed
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116103573) c1989tl c1989tr (by decide +kernel) c1989tl_closed c1989tr_closed
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 20489077537
noncomputable def c1990tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c0fd33ff0c031003c4c0fc30ff00ff0000c033f00ffc00ffc
noncomputable def c1990tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffff3fffcc3fc33ffccffc33ce0ff3b303203ff4cffd0c03b303f
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1990t⟩
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990tl.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990tr.values = true := by
  decide +kernel
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 21769077537
noncomputable def c1991t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff03ff730320c038c031000c033f0303f000f1
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1991t⟩
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991t.values = true := by
  decide +kernel
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 73117537
noncomputable def c1992tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031003c4c3fc03ff0cffc0ffc0c0fc000c033f003fc003fc
noncomputable def c1992tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc30ff0c33ce0ff3833c333ff73032303f4c3fd03ff4300e
noncomputable def c1992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1992tl c1992tr
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1992t⟩
theorem c1992tl_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tl.values = true := by
  decide +kernel
theorem c1992tr_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tr.values = true := by
  decide +kernel
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1992tl c1992tr (by decide +kernel) c1992tl_closed c1992tr_closed
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 137117537
noncomputable def c1993t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c0ffdcc0c8300e300c400f1000c033f0303f003fd
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1993t⟩
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 2) c1993t.values = true := by
  decide +kernel
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 201117537
noncomputable def c1994tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca07bad00f1cd001580000a075aa0000281000a03c72c11ad00f1cd0000000006000560007894d6a8001e2535ad00f1cd0
noncomputable def c1994tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd77478e7ba51ad1e39ee9d6b478e7ba7bad1e39ee946a8001df1408a00f15e5d6a80002e77baa0000b9dd758001df1408d1e39ee9
noncomputable def c1994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31693205) c1994tll c1994tlr
noncomputable def c1994trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd6ba03c599b5ad0000a5eeeb400029791ae80f166646b4001e8fb5dd0007a3ed50a0000e08002800060e023403c68b80041e39a4e
noncomputable def c1994trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd774005f54d1ad0017d53d6b4005f54fbad0017d53eeba03bf4cc0041e2bd5300011ccd00d1ae80efd33d6ba03bf4cc08d00efd53
noncomputable def c1994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4101292103270) c1994trl c1994trr
noncomputable def c1994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739405464450) c1994tl c1994tr
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c7203c40038000), (unpackWindows 13 3 5 0x775dd6ba8d775dd775ad6b48d6808d6b54015800200028000), c1994t⟩
theorem c1994tll_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tll.values = true := by
  decide +kernel
theorem c1994tlr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tlr.values = true := by
  decide +kernel
theorem c1994tl_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31693205) c1994tll c1994tlr (by decide +kernel) c1994tll_closed c1994tlr_closed
theorem c1994trl_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994trl.values = true := by
  decide +kernel
theorem c1994trr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994trr.values = true := by
  decide +kernel
theorem c1994tr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4101292103270) c1994trl c1994trr (by decide +kernel) c1994trl_closed c1994trr_closed
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739405464450) c1994tl c1994tr (by decide +kernel) c1994tl_closed c1994tr_closed
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 393117537
noncomputable def c1995tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cf0c0fc00cf0c33c03cf33cf00cfc00cf0000c00f300f3c333f0
noncomputable def c1995tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f4ccfd300f4c33d33cf403f130fc40cf1003c4c0f1333c4cff1
noncomputable def c1995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1995tll c1995tlr
noncomputable def c1995trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33b30ceccc383f0ecfc38300ecc038cffd30ff40ffdcc0c8330e
noncomputable def c1995trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0f3fc30cf0f33c303f0f30c30f30f3fcecf33b33ce0c30f3cc3
noncomputable def c1995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1995trl c1995trr
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1995t⟩
theorem c1995tll_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tll.values = true := by
  decide +kernel
theorem c1995tlr_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tlr.values = true := by
  decide +kernel
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1995tll c1995tlr (by decide +kernel) c1995tll_closed c1995tlr_closed
theorem c1995trl_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995trl.values = true := by
  decide +kernel
theorem c1995trr_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995trr.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1995trl c1995trr (by decide +kernel) c1995trl_closed c1995trr_closed
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 457117537
noncomputable def c1996tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f4ccfd03fc40f31003c40f3d300c403fc03ff00ff0000c033f0303f00331
noncomputable def c1996tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c3fc30330c33ce0ff3833c30ffc83cf20cfcb303203ff4cffd0c3c8300e
noncomputable def c1996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1996tl c1996tr
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1996t⟩
theorem c1996tl_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tl.values = true := by
  decide +kernel
theorem c1996tr_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tr.values = true := by
  decide +kernel
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1996tl c1996tr (by decide +kernel) c1996tl_closed c1996tr_closed
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 521117537
noncomputable def c1997tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f0ccfc003f0c0fc0c3f0333c03cf0000c00cf0c33c33cf0
noncomputable def c1997tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf100fc4c0f1033c70cf1300c400f1033f30cfc333f300f1
noncomputable def c1997tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c1997tlll c1997tllr
noncomputable def c1997tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03d33cf43ff1cffc4c03d03fc70ff130fc433f1ccfc4cff1
noncomputable def c1997tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ff4c3fdf0ff40ffdf33f403fd303f7c0fd333f703fd
noncomputable def c1997tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249661) c1997tlrl c1997tlrr
noncomputable def c1997tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c1997tll c1997tlr
noncomputable def c1997trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ec0c3b3f320c03b300ec3cc8cf32f3ff7303203cc83f32
noncomputable def c1997trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0ce0f33b3f0e0c33b30cec3c38cf0e0cc3b330e03c383f0e
noncomputable def c1997trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c1997trll c1997trlr
noncomputable def c1997trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c30f30cffce0c30f30c33cf383fce3f33833ceccf3b3fce
noncomputable def c1997trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff0ccfc30ff0f3fc33cf0c0fc33f30c33c3ccf0f0fc3
noncomputable def c1997trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212163) c1997trrl c1997trrr
noncomputable def c1997tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c1997trl c1997trr
noncomputable def c1997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1997tl c1997tr
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0x3f30ccc00), c1997t⟩
theorem c1997tlll_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tlll.values = true := by
  decide +kernel
theorem c1997tllr_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tllr.values = true := by
  decide +kernel
theorem c1997tll_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c1997tlll c1997tllr (by decide +kernel) c1997tlll_closed c1997tllr_closed
theorem c1997tlrl_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tlrl.values = true := by
  decide +kernel
theorem c1997tlrr_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tlrr.values = true := by
  decide +kernel
theorem c1997tlr_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249661) c1997tlrl c1997tlrr (by decide +kernel) c1997tlrl_closed c1997tlrr_closed
theorem c1997tl_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c1997tll c1997tlr (by decide +kernel) c1997tll_closed c1997tlr_closed
theorem c1997trll_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997trll.values = true := by
  decide +kernel
theorem c1997trlr_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997trlr.values = true := by
  decide +kernel
theorem c1997trl_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c1997trll c1997trlr (by decide +kernel) c1997trll_closed c1997trlr_closed
theorem c1997trrl_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997trrl.values = true := by
  decide +kernel
theorem c1997trrr_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997trrr.values = true := by
  decide +kernel
theorem c1997trr_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212163) c1997trrl c1997trrr (by decide +kernel) c1997trrl_closed c1997trrr_closed
theorem c1997tr_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c1997trl c1997trr (by decide +kernel) c1997trl_closed c1997trr_closed
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1997tl c1997tr (by decide +kernel) c1997tl_closed c1997tr_closed
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 585117537
noncomputable def c1998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103ff4c031330c4cf31303f0ccfc000c033f00ffc0cffc
noncomputable def c1998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c00030300c0f03cffc8300ecf0cb3f32ccfc83c0e
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1998t⟩
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tl.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tr.values = true := by
  decide +kernel
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 713117537
noncomputable def c1999tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c400f103ff03ffc3fff0f0fc0cff00ff0000c033f0303f0f3fc
noncomputable def c1999tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc33ce0ff3833f333ff73032303f4c3fd03ff4300e
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1999t⟩
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tl.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tr.values = true := by
  decide +kernel
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 1033117537
noncomputable def c2000tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300c400f103fc4c0fc000c033f003fc00ffc
noncomputable def c2000tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30ff3833f303fcc300e03ff4cffdcc0c833ce
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2000t⟩
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 2) c2000tl.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 2) c2000tr.values = true := by
  decide +kernel
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 2) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 1097117537
noncomputable def c2001tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff40ff1303f4c031000c033f0303f000f1
noncomputable def c2001tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc33ce33ff730320c0383fce
noncomputable def c2001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2001tl c2001tr
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2001t⟩
theorem c2001tl_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001tl.values = true := by
  decide +kernel
theorem c2001tr_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001tr.values = true := by
  decide +kernel
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2001tl c2001tr (by decide +kernel) c2001tl_closed c2001tr_closed
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 1161117537
noncomputable def c2002tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff40ff1303f403fd303f0c031000c033f003fc000f1
noncomputable def c2002tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc3fce0cfcc0ff30c03833ce33ff7303203fc80fce
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2002t⟩
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002tl.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002tr.values = true := by
  decide +kernel
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 1225117537
noncomputable def c2003t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff303ff730320c038c031000c033f0303f000f1
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2003t⟩
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003t.values = true := by
  decide +kernel
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 72997557
noncomputable def c2004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccef338c32ffc700d303b3f1c3c43f1c0c403003f30fc03c4ff1
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2004t⟩
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  decide +kernel
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 136997557
noncomputable def c2005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c403100c00fcc3f3031
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccef338c323fc7ff1c034c0e
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2005t⟩
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tl.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 200997557
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c40fc00c00f0c3c30fc
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33038ccef3380323fc7ff1c034c32
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 264997557
noncomputable def c2007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccef338c32ffc700d303b3f1c3c43f1c0c403003f30fc03c4ff1
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2007t⟩
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  decide +kernel
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 392997557
noncomputable def c2008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc70f133c7cf1c3f303100c303003f00f1
noncomputable def c2008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f038ccef338c323fc7ff1c034c0e
noncomputable def c2008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2008tl c2008tr
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2008t⟩
theorem c2008tl_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tl.values = true := by
  decide +kernel
theorem c2008tr_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tr.values = true := by
  decide +kernel
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2008tl c2008tr (by decide +kernel) c2008tl_closed c2008tr_closed
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 456997557
noncomputable def c2009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c403100c00fcc3f3031
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccef338c323fc7ff1c034c0e
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2009t⟩
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 840997557
noncomputable def c2010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccccef338c32ffc700d303b3f1c3c43f1c0c403003f30fc03c4ff1
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2010t⟩
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  decide +kernel
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 904997557
noncomputable def c2011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00fcc3f00f1
noncomputable def c2011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330ccccec034c32303bcce
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2011t⟩
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tl.values = true := by
  decide +kernel
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tr.values = true := by
  decide +kernel
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 1032997557
noncomputable def c2012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c40fc00c00f0c3c30fc
noncomputable def c2012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccef338c323fc7ff1c034c0e
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2012t⟩
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tl.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tr.values = true := by
  decide +kernel
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 1096997557
noncomputable def c2013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccccef338c32ffc700d303b3f1c3c43f1c0c403003f30fc03c4ff1
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2013t⟩
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  decide +kernel
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 73037557
noncomputable def c2014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc70f133c7cf1c3f303100c303003f00f1
noncomputable def c2014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cccef338c0330c8c0e3fc7ff1c037c0e
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2014t⟩
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  decide +kernel
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 137037557
noncomputable def c2015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc703100c00fcc3f00f1
noncomputable def c2015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fcce300cc0effc700d30c8cce
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2015t⟩
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tl.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tr.values = true := by
  decide +kernel
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 265037557
noncomputable def c2016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00fcc3f00f1
noncomputable def c2016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03000f003300cccec034c32303bcce
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2016t⟩
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tl.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tr.values = true := by
  decide +kernel
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 393037557
noncomputable def c2017tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c37c00df303433f130cc400f10ffc4c031333f0c3fc0f0f00030030c0303c303f0cc31
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc0cfc0300c0cf3ce3c338fcce3c00c300ecc3cb3cf2cf0cbc0cdf33373032cccc83c0e
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c2017t⟩
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 2) c2017tl.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 2) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 2) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 521037557
noncomputable def c2018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f100c703100c00fcc3f00f1
noncomputable def c2018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cccef338c03c038c0ec034c32003bc0e
noncomputable def c2018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2018tl c2018tr
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2018t⟩
theorem c2018tl_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tl.values = true := by
  decide +kernel
theorem c2018tr_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tr.values = true := by
  decide +kernel
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2018tl c2018tr (by decide +kernel) c2018tl_closed c2018tr_closed
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2019M : Machine 4 := unpackMachine4 905037557
noncomputable def c2019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc703100c00fcc3f00f1
noncomputable def c2019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcce30ccc0effc700d30c8cce
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2019t⟩
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tl.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tr.values = true := by
  decide +kernel
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 1033037557
noncomputable def c2020tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33133cc4c03130ff0cffc330c430fc333f000fc000c00cf0303f03cfc
noncomputable def c2020tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c37c0cd30c37c30d33c37c00d330343ff100fc433f130037cc0d
noncomputable def c2020tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2020tll c2020tlr
noncomputable def c2020trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300e0f03b33f2cc3cb3cf2cffcb3c32ccccbcfcd00f37c3cdcc0cb3f32
noncomputable def c2020trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff330f0ccfc333ccccffce0c0ccfcce3c3383cce3cf38f033
noncomputable def c2020tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2020trl c2020trr
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c2020t⟩
theorem c2020tll_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020tll.values = true := by
  decide +kernel
theorem c2020tlr_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020tlr.values = true := by
  decide +kernel
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2020tll c2020tlr (by decide +kernel) c2020tll_closed c2020tlr_closed
theorem c2020trl_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020trl.values = true := by
  decide +kernel
theorem c2020trr_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020trr.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2020trl c2020trr (by decide +kernel) c2020trl_closed c2020trr_closed
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 1161037557
noncomputable def c2021tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc43ff130cc400f10cfc4c3fc300c4c0fc000c003f0333f0cc31
noncomputable def c2021tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0cd33334c30df0c34c0cd33037cc0d30037c00d03034030d
noncomputable def c2021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c2021tll c2021tlr
noncomputable def c2021trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3380cce0f03800ce0c33b30f2cf3cb3332cc0cb3c32003c8300e
noncomputable def c2021trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33333cccc0c330f0ccfc33000cc30333f33833ce3cf38f033
noncomputable def c2021tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c2021trl c2021trr
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c2021t⟩
theorem c2021tll_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tll.values = true := by
  decide +kernel
theorem c2021tlr_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tlr.values = true := by
  decide +kernel
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c2021tll c2021tlr (by decide +kernel) c2021tll_closed c2021tlr_closed
theorem c2021trl_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021trl.values = true := by
  decide +kernel
theorem c2021trr_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021trr.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c2021trl c2021trr (by decide +kernel) c2021trl_closed c2021trr_closed
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 73077557
noncomputable def c2022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc70f133c7cf1c3f303100c303003f00f1
noncomputable def c2022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03f038ccef338c323fc7ff1c0f4c0e
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2022t⟩
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tl.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tr.values = true := by
  decide +kernel
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 137077557
noncomputable def c2023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300cccef338c32ffc703d303b3f1c3c43f1c0c403003f30fc03c4ff1
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2023t⟩
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  decide +kernel
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 265077557
noncomputable def c2024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00fcc3f00f1
noncomputable def c2024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00cccec0f4c32303bcce
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2024t⟩
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  decide +kernel
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 393077557
noncomputable def c2025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf103f30fc00c003cc0f3031
noncomputable def c2025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300fc0e333bccec0f4c32cfc4ff1ffc4c0e
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2025t⟩
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tl.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tr.values = true := by
  decide +kernel
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 457077557
noncomputable def c2026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc703100c00fcc3f00f1
noncomputable def c2026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cccef338c32ffc403dc0f4c0e
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2026t⟩
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tl.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tr.values = true := by
  decide +kernel
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 521077557
noncomputable def c2027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc403100c00fcc3f3031
noncomputable def c2027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033038ccef33800effc703d30cb00e
noncomputable def c2027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2027tl c2027tr
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2027t⟩
theorem c2027tl_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tl.values = true := by
  decide +kernel
theorem c2027tr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tr.values = true := by
  decide +kernel
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2027tl c2027tr (by decide +kernel) c2027tl_closed c2027tr_closed
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 905077557
noncomputable def c2028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc703100c00fcc3f00f1
noncomputable def c2028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcce30ccc0effc703d30c8cce
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2028t⟩
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tl.values = true := by
  decide +kernel
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tr.values = true := by
  decide +kernel
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 1033077557
noncomputable def c2029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccccef338c32ffc703d303b3f1c3c43f1c0c403003f30fc03c4ff1
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2029t⟩
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  decide +kernel
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 1161077557
noncomputable def c2030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00fcc3f00f1
noncomputable def c2030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c338ccef338c0e00f703d30c80ce
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2030t⟩
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  decide +kernel
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 73117557
noncomputable def c2031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc70f133c7cf1c3f303100c303c03f00f1
noncomputable def c2031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cccef338cc330c8c0e3fc7ff1c0f7c0e
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2031t⟩
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tl.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tr.values = true := by
  decide +kernel
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 137117557
noncomputable def c2032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc703100c00fcc3f00f1
noncomputable def c2032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fcce330cc0effc703d30c8cce
noncomputable def c2032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2032tl c2032tr
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2032t⟩
theorem c2032tl_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tl.values = true := by
  decide +kernel
theorem c2032tr_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tr.values = true := by
  decide +kernel
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2032tl c2032tr (by decide +kernel) c2032tl_closed c2032tr_closed
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 201117557
noncomputable def c2033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc403100c00fcc3f3031
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3333bcce330f00effc703d30c8c0e
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2033t⟩
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tl.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 393117557
noncomputable def c2034tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x3281000aa00000281ed3b4000002812e72ed467a8f4ce72ebe9ba8f40172ed467a8f4ce72ed467a8f40172ebe9ba8f47769d002fa8e4000aabe9ba8f4ed3b400007894000000000018000000d4668180000aa0000789400005002fa8e42e72ebe9ba8f4
noncomputable def c2034tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xcbbb4002fa6c5ce7398cf51cb92abb4002fa6c5017398cf51cb9ce739d3751cb9000b98cf51cb92e7398cf51cb901739d3751cb900005d3751ca9000b9d3751cb9000aabea33ea10000005f519950172e00000b9da772e00000b9d00005000f1ca92e739d3751cb9
noncomputable def c2034tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2362454657) c2034tll c2034tlr
noncomputable def c2034trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xb9be9ba746000b900007746ed3b9000077462e5dd002faa36000050000050e00005d466850ece5dd002faa360154500000382cbbb400017ee9cbbb405f519f52e72ebea33ee90172e05f4dee92e72e05f4dee9ce72e05f4dee9ce72ebea33ee9a768500000382
noncomputable def c2034trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xce5ddbea33d53ce5dd05f4dd532e5ddbea33d530155d05f4dd53000b900017d3bed3b900017d3b2e5dd05f4dd537769d00000a5e0155d05f51a4ece5dd05f51a4e2e739d467a7462e739be9ba746ce739be9ba74601739d467a746ce739d467a74600000bea33403
noncomputable def c2034tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25536778446662) c2034trl c2034trr
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2100741519908049) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x2fad467abe9ba00017bea3305f5105f4dd46680000700000), (unpackWindows 17 4 5 0x7769dce5dd2e5dd0155ded3b9ce7392e73901739000b9ed3b4cbbb4ce72e2e72e0172e000aa0000500000), c2034t⟩
theorem c2034tll_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tll.values = true := by
  decide +kernel
theorem c2034tlr_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tlr.values = true := by
  decide +kernel
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2362454657) c2034tll c2034tlr (by decide +kernel) c2034tll_closed c2034tlr_closed
theorem c2034trl_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034trl.values = true := by
  decide +kernel
theorem c2034trr_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034trr.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25536778446662) c2034trl c2034trr (by decide +kernel) c2034trl_closed c2034trr_closed
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2100741519908049) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 521117557
noncomputable def c2035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c40f100c00fcc3f30f1
noncomputable def c2035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cccef338cc3cc38f0e30c8c0e0c3bf0e
noncomputable def c2035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2035tl c2035tr
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2035t⟩
theorem c2035tl_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tl.values = true := by
  decide +kernel
theorem c2035tr_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tr.values = true := by
  decide +kernel
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2035tl c2035tr (by decide +kernel) c2035tl_closed c2035tr_closed
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 841117557
noncomputable def c2036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00fcc3f00f1
noncomputable def c2036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfcce33cfc0ec0f4c323038cce
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2036t⟩
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tl.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tr.values = true := by
  decide +kernel
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 1033117557
noncomputable def c2037tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03d303f400f10cfc40ff10cff00ffc000c00ff0303f0c031
noncomputable def c2037tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc3fce3c3cc33f30c038f0ce03ff4cffdcc0c833ce
noncomputable def c2037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2037tl c2037tr
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2037t⟩
theorem c2037tl_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037tl.values = true := by
  decide +kernel
theorem c2037tr_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037tr.values = true := by
  decide +kernel
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2037tl c2037tr (by decide +kernel) c2037tl_closed c2037tr_closed
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 1161117557
noncomputable def c2038tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff40ffdf00f4c0fd00ff400f10cfc4c0fc000c00ff0300c40ff1
noncomputable def c2038tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc3fce3c3cc33f33c33833cecc0c80ff20c0380fce
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2038t⟩
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tl.values = true := by
  decide +kernel
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tr.values = true := by
  decide +kernel
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 1288997577
noncomputable def c2039tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc0fff033fc3cff00ffc3c3f003fc303f0000c003f030fc30ff0
noncomputable def c2039tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffcf3ff303fc03ff30ffc303f3c0fc000f000fcc03f003fc
noncomputable def c2039tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c2039tlll c2039tllr
noncomputable def c2039tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cff10ffc40ff1c3fc4cff1300c400f1cfff0fffcffff300f1
noncomputable def c2039tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fcd33f34c3cdf0f340fcdf033403cd3ffc7fff13033703cd
noncomputable def c2039tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c2039tlrl c2039tlrr
noncomputable def c2039tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2039tll c2039tlr
noncomputable def c2039trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f2f0fcb00f200fcb03f2fff3730320ff373fcd3ff3400f2
noncomputable def c2039trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff2fffcbcff20ffcb3ff203fcb0ff2ccfc8f3f2fcfc8cff2
noncomputable def c2039trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2039trll c2039trlr
noncomputable def c2039trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fce3ff38cfcef3f383fcefcf380fce0cf3b33ce3cf3b0fce
noncomputable def c2039trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcff3f3fc3cf03f3f0fcf00f3f03cfc003c00cfc033cc3cf
noncomputable def c2039trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262094) c2039trrl c2039trrr
noncomputable def c2039tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2039trl c2039trr
noncomputable def c2039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249805) c2039tl c2039tr
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2039t⟩
theorem c2039tlll_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039tlll.values = true := by
  decide +kernel
theorem c2039tllr_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039tllr.values = true := by
  decide +kernel
theorem c2039tll_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c2039tlll c2039tllr (by decide +kernel) c2039tlll_closed c2039tllr_closed
theorem c2039tlrl_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039tlrl.values = true := by
  decide +kernel
theorem c2039tlrr_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039tlrr.values = true := by
  decide +kernel
theorem c2039tlr_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c2039tlrl c2039tlrr (by decide +kernel) c2039tlrl_closed c2039tlrr_closed
theorem c2039tl_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2039tll c2039tlr (by decide +kernel) c2039tll_closed c2039tlr_closed
theorem c2039trll_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039trll.values = true := by
  decide +kernel
theorem c2039trlr_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039trlr.values = true := by
  decide +kernel
theorem c2039trl_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2039trll c2039trlr (by decide +kernel) c2039trll_closed c2039trlr_closed
theorem c2039trrl_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039trrl.values = true := by
  decide +kernel
theorem c2039trrr_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039trrr.values = true := by
  decide +kernel
theorem c2039trr_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262094) c2039trrl c2039trrr (by decide +kernel) c2039trrl_closed c2039trrr_closed
theorem c2039tr_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2039trl c2039trr (by decide +kernel) c2039trl_closed c2039trr_closed
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249805) c2039tl c2039tr (by decide +kernel) c2039tl_closed c2039tr_closed
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 8968997577
noncomputable def c2040tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f34cfcd03fc4cf31003c4c0cd300c40ffc33ff0c0fc000c00ff030ff0c331
noncomputable def c2040tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303cfc3f3f000f0cf383fcec033c3ff2cffcb33f2cc3c833f203fc8300e
noncomputable def c2040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2040tl c2040tr
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2040t⟩
theorem c2040tl_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040tl.values = true := by
  decide +kernel
theorem c2040tr_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040tr.values = true := by
  decide +kernel
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2040tl c2040tr (by decide +kernel) c2040tl_closed c2040tr_closed
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 16648997577
noncomputable def c2041tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xf58c0001df648202c77d36d60850f1df4db582d63000077d9000001d1751140000000000c0000007511c3000052000074451480b1df4db58
noncomputable def c2041tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x50f580007311608207d36e02d14851f4db80f485207d36e02d000000003140400004470c501005211751507548207d36e02d
noncomputable def c2041tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1408749274369) c2041tll c2041tlr
noncomputable def c2041trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x50f5801df4cc8000500745d2280b5801df4cc800050000080e1481400001c096319000007020000117511c0800057511c80e
noncomputable def c2041trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x8208077d32dbc85201df4cb6f5208077d32dbcf58c0000191f8202c01df5938850f007456762d6300000647c52141d174f47
noncomputable def c2041tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 360687066404430) c2041trl c2041trr
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 566068099796093) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x77c745d1df4d175100745d4470001c0000), (unpackWindows 14 3 6 0x8208148202148143d680b5852142143cf58c2d632080b5202c0148000140000), c2041t⟩
theorem c2041tll_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tll.values = true := by
  decide +kernel
theorem c2041tlr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tlr.values = true := by
  decide +kernel
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1408749274369) c2041tll c2041tlr (by decide +kernel) c2041tll_closed c2041tlr_closed
theorem c2041trl_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041trl.values = true := by
  decide +kernel
theorem c2041trr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041trr.values = true := by
  decide +kernel
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 360687066404430) c2041trl c2041trr (by decide +kernel) c2041trl_closed c2041trr_closed
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 566068099796093) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 23048997577
noncomputable def c2042tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f37303230f340ff1303340fcd300c4c0fc03ff00ff0000c033f00ffc000f1
noncomputable def c2042tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffc3ffc03ffc00ff00ffc0ffc300e0cf380ff230fc833f233fc83fce
noncomputable def c2042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2042tl c2042tr
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2042t⟩
theorem c2042tl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tl.values = true := by
  decide +kernel
theorem c2042tr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tr.values = true := by
  decide +kernel
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2042tl c2042tr (by decide +kernel) c2042tl_closed c2042tr_closed
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 73037577
noncomputable def c2043tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfffc03ff03ffc303f0cff0f3fc3c0fcf0fc003f030fc0c0f0000c3c030f03c00ff0
noncomputable def c2043tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0cdf0034c0cd3ffc40ff10ffc7fff13cfc7f0f10cfc400f1300c7c0313c3c7f3f1
noncomputable def c2043tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2043tll c2043tlr
noncomputable def c2043trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ce3c33bf0ce0c03bf3f203fcbf00e0cfcbcfcdcc0c80fcd30f37c3cd33f34f3f2
noncomputable def c2043trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0fff0303c0cf303fcc0c3f03fc00fffce3c00c3fcefcf380fce3ff383303
noncomputable def c2043tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c2043trl c2043trr
noncomputable def c2043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2043tl c2043tr
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2043t⟩
theorem c2043tll_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tll.values = true := by
  decide +kernel
theorem c2043tlr_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tlr.values = true := by
  decide +kernel
theorem c2043tl_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2043tll c2043tlr (by decide +kernel) c2043tll_closed c2043tlr_closed
theorem c2043trl_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043trl.values = true := by
  decide +kernel
theorem c2043trr_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043trr.values = true := by
  decide +kernel
theorem c2043tr_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c2043trl c2043trr (by decide +kernel) c2043trl_closed c2043trr_closed
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2043tl c2043tr (by decide +kernel) c2043tl_closed c2043tr_closed
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 137037577
noncomputable def c2044tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c4c031003c40ffc000c00ff0303f0cffc
noncomputable def c2044tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc8cfcdcc0c8c0cd03fc4cff130034c3cd
noncomputable def c2044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2044tll c2044tlr
noncomputable def c2044tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc0f33030fc0f3003cff3830030cc0f33cecc33833ce0c0380ff20ffcb3ff2cc0383fce
noncomputable def c2044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c2044tl c2044tr
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2044t⟩
theorem c2044tll_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tll.values = true := by
  decide +kernel
theorem c2044tlr_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tlr.values = true := by
  decide +kernel
theorem c2044tl_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2044tll c2044tlr (by decide +kernel) c2044tll_closed c2044tlr_closed
theorem c2044tr_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tr.values = true := by
  decide +kernel
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c2044tl c2044tr (by decide +kernel) c2044tl_closed c2044tr_closed
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 201037577
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcd33f34c0cd003c40ff130f34c0fc03ff00ff0000c033f00ffc0c031
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c3f030cf383fce0cc0c0ff233fc8c3f2303c803f20cfc8300e
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 393037577
noncomputable def c2046tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffc333f0c3fc03ff00c3c000c003f003fc0c0fc
noncomputable def c2046tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34c0cd3333400f1330c4c33133cc40ff1
noncomputable def c2046tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c2046tll c2046tlr
noncomputable def c2046trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f2cc3cb3cf20cfcb3f32cc0cb3c32cccc800f2
noncomputable def c2046trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c3fce0cc0c3c0e0ffcb3ff20c03833ce
noncomputable def c2046tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2046trl c2046trr
noncomputable def c2046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2046tl c2046tr
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2046t⟩
theorem c2046tll_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tll.values = true := by
  decide +kernel
theorem c2046tlr_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tlr.values = true := by
  decide +kernel
theorem c2046tl_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c2046tll c2046tlr (by decide +kernel) c2046tll_closed c2046tlr_closed
theorem c2046trl_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046trl.values = true := by
  decide +kernel
theorem c2046trr_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046trr.values = true := by
  decide +kernel
theorem c2046tr_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2046trl c2046trr (by decide +kernel) c2046trl_closed c2046trr_closed
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2046tl c2046tr (by decide +kernel) c2046tl_closed c2046tr_closed
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 457037577
noncomputable def c2047tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c40ffc33ff00031303f0ccfc000c00ff0003f0c3fc
noncomputable def c2047tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcd30334cccd30f340ff130cc4cf31003c40c0d
noncomputable def c2047tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c2047tll c2047tlr
noncomputable def c2047trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfcb3cf200fc833f2ccccb3f32cc0c83c32cf0cb30f2
noncomputable def c2047trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f030ff3800030cc0c3c0e0ffcb3ff20c03833ce
noncomputable def c2047tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2047trl c2047trr
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2047t⟩
theorem c2047tll_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tll.values = true := by
  decide +kernel
theorem c2047tlr_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tlr.values = true := by
  decide +kernel
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c2047tll c2047tlr (by decide +kernel) c2047tll_closed c2047tlr_closed
theorem c2047trl_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047trl.values = true := by
  decide +kernel
theorem c2047trr_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047trr.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2047trl c2047trr (by decide +kernel) c2047trl_closed c2047trr_closed
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 521037577
noncomputable def c2048tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30334c3cd03cc400f103fc40ffc300c4c0fc000c00ff000ff00331
noncomputable def c2048tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0c0c0e0cf383fce03fc83ff2cc0c830f20cfc8300e
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c2048t⟩
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048tl.values = true := by
  decide +kernel
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048tr.values = true := by
  decide +kernel
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 777037577
noncomputable def c2049tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c400f1300c4fffcffff3c03103ff0f0fcfc3f0c0fc000c00ff0f03f03ffc
noncomputable def c2049tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f37c3cdf0337c00d3033403cd3ffc40ff10ffc4f3f1fc3c433f1fcfc7fff1
noncomputable def c2049tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2049tll c2049tlr
noncomputable def c2049trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf38f3ce3c338300efc03bf0cefcfc833f23cfcb303233f37cfcdfc0c80ff2
noncomputable def c2049trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33ffccc0f333cccff3330fcccf033fc0ccffce03f383fcefff383333
noncomputable def c2049tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c2049trl c2049trr
noncomputable def c2049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2049tl c2049tr
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2049t⟩
theorem c2049tll_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049tll.values = true := by
  decide +kernel
theorem c2049tlr_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049tlr.values = true := by
  decide +kernel
theorem c2049tl_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2049tll c2049tlr (by decide +kernel) c2049tll_closed c2049tlr_closed
theorem c2049trl_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049trl.values = true := by
  decide +kernel
theorem c2049trr_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049trr.values = true := by
  decide +kernel
theorem c2049tr_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c2049trl c2049trr (by decide +kernel) c2049trl_closed c2049trr_closed
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2049tl c2049tr (by decide +kernel) c2049tl_closed c2049tr_closed
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 841037577
noncomputable def c2050tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f34cfcd00f340ff130334c3cd300c40ffc0fff0c0fc000c00ff00cff000f1
noncomputable def c2050tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf330fccc3fce0cf380fce0cccc3ff23ffc8f3f23c3c833f203fc8300e
noncomputable def c2050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2050tl c2050tr
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2050t⟩
theorem c2050tl_closed : every (GhostNGram.checkLocal c2050M c2050S 2) c2050tl.values = true := by
  decide +kernel
theorem c2050tr_closed : every (GhostNGram.checkLocal c2050M c2050S 2) c2050tr.values = true := by
  decide +kernel
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 2) c2050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2050tl c2050tr (by decide +kernel) c2050tl_closed c2050tr_closed
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 1033037577
noncomputable def c2051tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333400f103fc4c0cd033f00ffc000c00ff0303f0c031
noncomputable def c2051tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc33ce0ff3833330cfc80ff233f37303200fc8300e
noncomputable def c2051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2051tl c2051tr
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2051t⟩
theorem c2051tl_closed : every (GhostNGram.checkLocal c2051M c2051S 2) c2051tl.values = true := by
  decide +kernel
theorem c2051tr_closed : every (GhostNGram.checkLocal c2051M c2051S 2) c2051tr.values = true := by
  decide +kernel
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 2) c2051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2051tl c2051tr (by decide +kernel) c2051tl_closed c2051tr_closed
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 1097037577
noncomputable def c2052tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf1303c40cf133cc4cc3130cc400f133ff0c3fc03ff0c0fc000c00ff0333f0c031
noncomputable def c2052tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33332cc0cb3c3230f340ccd33334cfcd00334c30d33c34c00d03fc4cff133034c0cd
noncomputable def c2052tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2052tll c2052tlr
noncomputable def c2052trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0eccc383f0ecf03b300e0f038330ecffc80ff20ffc833f2cc3cb3cf2ccfc8300e
noncomputable def c2052trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f330cccf3c3300ccf3333cc0cf3fce0c0cf33cecf33833ce0ff383c33
noncomputable def c2052tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2052trl c2052trr
noncomputable def c2052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2052tl c2052tr
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2052t⟩
theorem c2052tll_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052tll.values = true := by
  decide +kernel
theorem c2052tlr_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052tlr.values = true := by
  decide +kernel
theorem c2052tl_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2052tll c2052tlr (by decide +kernel) c2052tll_closed c2052tlr_closed
theorem c2052trl_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052trl.values = true := by
  decide +kernel
theorem c2052trr_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052trr.values = true := by
  decide +kernel
theorem c2052tr_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2052trl c2052trr (by decide +kernel) c2052trl_closed c2052trr_closed
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2052tl c2052tr (by decide +kernel) c2052tl_closed c2052tr_closed
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 1161037577
noncomputable def c2053tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c40ffc33ff0c031303f0ccfc000c003f003fc0c3fc
noncomputable def c2053tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcd30334cccd30f34030d33cc400f103fc40f0d
noncomputable def c2053tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c2053tll c2053tlr
noncomputable def c2053trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff2cf3c833f2ccfc800f2cf0cb3332cfccb30f2
noncomputable def c2053trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f330ff380c330cccc0ccecffc8300e0f03833ce
noncomputable def c2053tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c2053trl c2053trr
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2053t⟩
theorem c2053tll_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053tll.values = true := by
  decide +kernel
theorem c2053tlr_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053tlr.values = true := by
  decide +kernel
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c2053tll c2053tlr (by decide +kernel) c2053tll_closed c2053tlr_closed
theorem c2053trl_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053trl.values = true := by
  decide +kernel
theorem c2053trr_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053trr.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c2053trl c2053trr (by decide +kernel) c2053trl_closed c2053trr_closed
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 1289077577
noncomputable def c2054tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff0300f03ff0cffc0fff0c3fc0cff0000c0c03003fc3cff0
noncomputable def c2054tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffccfff30ffc33ff3cffc30ff3c3fcf03f003fcc0ff00ffc
noncomputable def c2054tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c2054tlll c2054tllr
noncomputable def c2054tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff1f3fc730f103fc70ff1003c700f1ffff0c031f00c430f1
noncomputable def c2054tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff703fd30ff7c3fd303f7c0fdcffc4fff1fffc403fd
noncomputable def c2054tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2054tlrl c2054tlrr
noncomputable def c2054tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c2054tll c2054tlr
noncomputable def c2054trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f2ccfcb30320c3cb30f2cfff4fffd33ff7cffd0fff7fffd
noncomputable def c2054trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e3c03b3ff23ffcbfff233fcbcff2fcfc80ff2c3fc83ff2
noncomputable def c2054trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c2054trll c2054trlr
noncomputable def c2054trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcefff3bcfce0ff3b3fce03f3b0fceccf38f3cefcf38cfce
noncomputable def c2054trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c3fcfcff3cffcfccf3cf3cf0c33f30cf0cf3ff3cf
noncomputable def c2054trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c2054trrl c2054trrr
noncomputable def c2054tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c2054trl c2054trr
noncomputable def c2054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c2054tl c2054tr
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2054t⟩
theorem c2054tlll_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tlll.values = true := by
  decide +kernel
theorem c2054tllr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tllr.values = true := by
  decide +kernel
theorem c2054tll_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c2054tlll c2054tllr (by decide +kernel) c2054tlll_closed c2054tllr_closed
theorem c2054tlrl_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tlrl.values = true := by
  decide +kernel
theorem c2054tlrr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tlrr.values = true := by
  decide +kernel
theorem c2054tlr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2054tlrl c2054tlrr (by decide +kernel) c2054tlrl_closed c2054tlrr_closed
theorem c2054tl_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c2054tll c2054tlr (by decide +kernel) c2054tll_closed c2054tlr_closed
theorem c2054trll_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054trll.values = true := by
  decide +kernel
theorem c2054trlr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054trlr.values = true := by
  decide +kernel
theorem c2054trl_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c2054trll c2054trlr (by decide +kernel) c2054trll_closed c2054trlr_closed
theorem c2054trrl_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054trrl.values = true := by
  decide +kernel
theorem c2054trrr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054trrr.values = true := by
  decide +kernel
theorem c2054trr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c2054trrl c2054trrr (by decide +kernel) c2054trrl_closed c2054trrr_closed
theorem c2054tr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c2054trl c2054trr (by decide +kernel) c2054trl_closed c2054trr_closed
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c2054tl c2054tr (by decide +kernel) c2054tl_closed c2054tr_closed
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 3849077577
noncomputable def c2055tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d668007ee055a678efaa1d699e3bea8559a001fb826ab0007894000000006000006e271800150001e2500001e3b894
noncomputable def c2055tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26ab477d9cdabac03f66d66ab00076c5abac001db140544771a9d9aac0000a0400000032810001138ca066ab00fd9b5
noncomputable def c2055tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548578945) c2055tll c2055tlr
noncomputable def c2055trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d3500f1dda000bb89d03ad350000b1e000a03c768800047713822a0a0000e095628000382b3700000e08002800040e
noncomputable def c2055trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x75a678ed5ddd69800757755a678ed5dca8a9e3b747455c03c6db95668000c1f759a000307d5698007577
noncomputable def c2055tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3106604522350) c2055trl c2055trr
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2949375318477) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xf1dc77101e3b89c0038000), (unpackWindows 12 3 5 0xabad3558a8abad355a68ab9d66aacdb4d402a00028000), c2055t⟩
theorem c2055tll_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055tll.values = true := by
  decide +kernel
theorem c2055tlr_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055tlr.values = true := by
  decide +kernel
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548578945) c2055tll c2055tlr (by decide +kernel) c2055tll_closed c2055tlr_closed
theorem c2055trl_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055trl.values = true := by
  decide +kernel
theorem c2055trr_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055trr.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3106604522350) c2055trl c2055trr (by decide +kernel) c2055trl_closed c2055trr_closed
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2949375318477) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 7689077577
noncomputable def c2056tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fc03ff0c0fc333f003fc330f0c33c000c00ff0300f0cf3c
noncomputable def c2056tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffdcc0c8c0fd333f4c3fd33cc400f1300c4cc3130cc40ff1
noncomputable def c2056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c2056tll c2056tlr
noncomputable def c2056trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff2cffc833f2ccfc80ff2cc3c83cf2ccccb3f320c3cb3cf2
noncomputable def c2056trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cfcff3f3f0fcc33f3ccfcc03f3c0f0f03833ce0ff3b330f
noncomputable def c2056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2056trl c2056trr
noncomputable def c2056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2056tl c2056tr
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2056t⟩
theorem c2056tll_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tll.values = true := by
  decide +kernel
theorem c2056tlr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tlr.values = true := by
  decide +kernel
theorem c2056tl_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c2056tll c2056tlr (by decide +kernel) c2056tll_closed c2056tlr_closed
theorem c2056trl_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056trl.values = true := by
  decide +kernel
theorem c2056trr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056trr.values = true := by
  decide +kernel
theorem c2056tr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2056trl c2056trr (by decide +kernel) c2056trl_closed c2056trr_closed
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2056tl c2056tr (by decide +kernel) c2056tl_closed c2056tr_closed
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 10249077577
noncomputable def c2057tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc50151484745f758216140001d184005200000140400001d17d1140000000000c0000007d11c300005200007445085211d17dd60
noncomputable def c2057tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2145117dd4e161614000021691485117dd4e1452141d17e1390052117d15c7485141d17e12951450745f84a548580001cd45
noncomputable def c2057tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1148241153) c2057tll c2057tlr
noncomputable def c2057trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x851445f2944e0001401d17c894858000694361485117ca513800050000080e1481400001c098521000007020000117d11c0800057d11c80e
noncomputable def c2057trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5144c745f29dc52171d17ce472144c745f29dd45210074587e5216001d17d48014845f3945e2148401d161fa160d00001a1f
noncomputable def c2057tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 357428351898702) c2057trl c2057trr
noncomputable def c2057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 357428352209797) c2057tl c2057tr
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x1d17d17d100745f4470001c0000), (unpackWindows 10 3 6 0x514848521521621614514508514148500148000140000), c2057t⟩
theorem c2057tll_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057tll.values = true := by
  decide +kernel
theorem c2057tlr_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057tlr.values = true := by
  decide +kernel
theorem c2057tl_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1148241153) c2057tll c2057tlr (by decide +kernel) c2057tll_closed c2057tlr_closed
theorem c2057trl_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057trl.values = true := by
  decide +kernel
theorem c2057trr_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057trr.values = true := by
  decide +kernel
theorem c2057tr_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 357428351898702) c2057trl c2057trr (by decide +kernel) c2057trl_closed c2057trr_closed
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 357428352209797) c2057tl c2057tr (by decide +kernel) c2057tl_closed c2057tr_closed
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 16649077577
noncomputable def c2058tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1b4800075ed8420001d7b690800075ed0150fcbe67400000032810000f38ca066da00075bd6d16001f7721058007ddca416001f77005400077940000000060000065e7180000077e5e500540000281
noncomputable def c2058tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa899df96bfa4160002e7db458000b9f44da03be999b4800fb82e9b6803ee0ba1058000b9f842003ee0b8002e5e740e000a03bf2880003f2f38282ee0000e0a8bb8000382000a000103a90800fb82e
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722225595266) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xefcbf2f01df979c0038000), (unpackWindows 12 3 5 0x9b68544db485210842089b5b45d20b841602a00028000), c2058t⟩
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tl.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tr.values = true := by
  decide +kernel
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722225595266) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 20489077577
noncomputable def c2059tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd30ff4c031003c40ff130ff00ffc000c00ff0303f0cffc
noncomputable def c2059tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ffcfffc3fcecc0ff30ff0ffc8300ecc0c833f203fc833ce
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2059t⟩
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tl.values = true := by
  decide +kernel
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tr.values = true := by
  decide +kernel
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 21769077577
noncomputable def c2060tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff40ff1303f4c3fd03ff0c031000c00ff0303f000f1
noncomputable def c2060tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fffcc0ff30ffccffc33ce0cfc80ff20c0383fce
noncomputable def c2060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2060tl c2060tr
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2060t⟩
theorem c2060tl_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060tl.values = true := by
  decide +kernel
theorem c2060tr_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060tr.values = true := by
  decide +kernel
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2060tl c2060tr (by decide +kernel) c2060tl_closed c2060tr_closed
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 73117577
noncomputable def c2061tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4c031003c40ff130ff00ffc000c00ff0303f0cffc
noncomputable def c2061tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0c33ce0ff3833c303fc83ff233ff730320cfc8300e
noncomputable def c2061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2061tl c2061tr
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2061t⟩
theorem c2061tl_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061tl.values = true := by
  decide +kernel
theorem c2061tr_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061tr.values = true := by
  decide +kernel
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2061tl c2061tr (by decide +kernel) c2061tl_closed c2061tr_closed
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 137117577
noncomputable def c2062tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd003c40ff1303f40ffc000c00ff0303f0c031
noncomputable def c2062tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c3fce0cf0c300ecc0c833f203fc833ce
noncomputable def c2062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2062tl c2062tr
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2062t⟩
theorem c2062tl_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tl.values = true := by
  decide +kernel
theorem c2062tr_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tr.values = true := by
  decide +kernel
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2062tl c2062tr (by decide +kernel) c2062tl_closed c2062tr_closed
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
