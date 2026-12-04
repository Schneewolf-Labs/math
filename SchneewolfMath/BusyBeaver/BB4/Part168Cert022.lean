import SchneewolfMath.BusyBeaver.BB4Partition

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
