import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c1208M : Machine 4 := unpackMachine4 24088635217
noncomputable def c1208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20cf4f3d0cc83c100c03f00304c3d
noncomputable def c1208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3bfce03cccce3fcbc0efc3bcce
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1208t⟩
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tl.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tr.values = true := by
  decide +kernel
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 24728635217
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0fff33bc0efc3bfce33c8f3d0cc80c100c033030f4ff2
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 25368635217
noncomputable def c1210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffff383f3fc38ff2f03bcce0cc8c3d3cf40c100c03f00f04cf2
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1210t⟩
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  decide +kernel
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 1566883217
noncomputable def c1211t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c03c030300c380c030030c03320c3c800c1000c0c0300c304f00e
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1211t⟩
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211t.values = true := by
  decide +kernel
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 1694883217
noncomputable def c1212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0ff03830efc38cc10ccb33000c30300304cf2
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1212t⟩
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  decide +kernel
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 1758883217
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8332f30403230c8001030433000c3030ccc0cc1
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03ff0e000c00ff03830efcc8cf2f3c8f0e
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 2014915217
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf04fc103043f0cfc0cc103c33303cc0c3000c30300cc30f0
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3c3c00fff38033303c30efc38ff20cc8cf2f03bcce
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 2014931217
noncomputable def c1215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303ff0e00cfc0e0cc8cf20c38cc13cc00c10cc0030c0c0c30ccc00cd
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1215t⟩
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  decide +kernel
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 2014995217
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc103f73f00304cc1ccc0f3000c303030c30f0
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ffce00ccc0f0c3bf0e33c8ff2f03bcce
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 2015011217
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf04fc1cfc00c13304f30c3c0c3000c3030ccc03f0
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3fcceff38033f03830e0cc8cf23fcbf0e
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 2206883217
noncomputable def c1218tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x6d330f3cf3e01b4cc0000cf806d33000cf3e01b4cc0cf3cf800097800e065c0025e0cf819700000000000c01b4cc0000030000758000064a0025e3cf81970
noncomputable def c1218tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1c0003444800093e0660790000000c41c0801d100000a0e25b4cf3cf80c400070006605925b4c000380c496d30033e03125b4c33cf80c400090e066079
noncomputable def c1218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50177) c1218tll c1218tlr
noncomputable def c1218trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x25b4c0000319c0007000296470002406606d4c000981981b530096cf3e071380000660509030000206607098025b00381c4e0096c33e07138000066070903
noncomputable def c1218trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x25b3e0653830002606606dcc025b000653830096c38194e0c00093e071e6f25b4c33e0319c96d33cf80c6700024381c79bc000901981b73
noncomputable def c1218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 165832985939047) c1218trl c1218trr
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 26743838) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x2066001980f3e00cf8000e03e064381900064f3cf0cf3c00cf0000c0000), (unpackWindows 5 3 6 0x25b25b4c00090001c0000), c1218t⟩
theorem c1218tll_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tll.values = true := by
  decide +kernel
theorem c1218tlr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tlr.values = true := by
  decide +kernel
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50177) c1218tll c1218tlr (by decide +kernel) c1218tll_closed c1218tlr_closed
theorem c1218trl_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218trl.values = true := by
  decide +kernel
theorem c1218trr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218trr.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 165832985939047) c1218trl c1218trr (by decide +kernel) c1218trl_closed c1218trr_closed
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 26743838) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 2334883217
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f040c133043c103c30f000c3030ccc33f0
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ffce00ccc0f0c3bf0e33c8ff2f03bcce
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 2398883217
noncomputable def c1220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc0ff03830efc38cc10ccb33000c30300304cf2
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1220t⟩
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  decide +kernel
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 2526883217
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8cc13f04332c3c33f000c3030ccc00c1
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c0f30fccc0ff33bfcef03830efc38033
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 5214883217
noncomputable def c1222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc0e33cbcf2c00f3323ccb0c100c00c10ccbf32
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1222t⟩
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  decide +kernel
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 5278883217
noncomputable def c1223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c0c8c32f0cb0c100c00010304032
noncomputable def c1223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003303fcf23ccbf3233cbc0e
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1223t⟩
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  decide +kernel
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 5534899217
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd00cb0cdc0340cd33340c1c307c3000c0c30000400d
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff3cbc0ec00cf32fcc833230cbc32ccc8cf2
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 5534907217
noncomputable def c1225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003303c00ef038003033433200c0c300304cf2
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1225t⟩
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  decide +kernel
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 5534915217
noncomputable def c1226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc0e000f003033433200c0c300304cf2
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1226t⟩
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  decide +kernel
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 5534931217
noncomputable def c1227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cc0ff03bf0ec00c0cd0cc833000c0c300304cf2
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1227t⟩
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  decide +kernel
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 5534939217
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccd3c37c0d0c37f0d00343010307c3000c0c300004c0d
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0fc00fc0efc3b30333c8f32fccbc3200c8c320ccbcf2
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 5534947217
noncomputable def c1229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f33cbc0ec00c0cd00c0c300304332
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1229t⟩
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  decide +kernel
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 5534955217
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cc0ffc3b0030c0c33233c80c100c0c300337c0e
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 5534979217
noncomputable def c1231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f000cc0ef03b0030cc8c3d03f7c0100c0c300304cf2
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1231t⟩
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  decide +kernel
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 5534987217
noncomputable def c1232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff038003c00c33233c80c100c0c3003f4c0e
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1232t⟩
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  decide +kernel
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 5534995217
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f33cbc0ec00c0fd00c0c300304332
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 5535011217
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc80fd0cc8cf20fc00c100c0c303cc03c1
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc30f3c3303f003fc3bcceff3b303
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 5535019217
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff203f433233c80c100c0c303cc03c1
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc30f3c3303f003fc3bcceff3b303
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 5535027217
noncomputable def c1236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c0c3303f003fc38ccecc0c3f20cc8cf2030403030c033003f7c0e
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1236t⟩
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  decide +kernel
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 5535035217
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03833233c8ff23cc00c100c0c300cc00fd
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f0f0f3c3303f303f33bfcec00f0c3
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 5598883217
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33200c8c32f0cbc0100c000130040c1
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c0030038c0ef03b003
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 5854899217
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c80cdc33403203070c100c0c30000400d
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc0ec0ccc0ffcc8cf20ccb3323ccbcf2
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 5854907217
noncomputable def c1240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c334332cccb0c100c0c3003040cd
noncomputable def c1240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033303fc0e33cbcf20038033
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1240t⟩
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tl.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tr.values = true := by
  decide +kernel
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 5854915217
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c334332cccb0c100c0c3003040cd
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c03333cbcf2f03b033
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 5854931217
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd0333400c1ccfc33ff0033043f30cc3c00330000c330300ccc33cf0
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0f300ccc33333cccf00e3cc3830f233f3403320f3c8ff0e
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 5854939217
noncomputable def c1243tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7db601c63c1f6d8f8d8f07db6de363c1f6dc78d8f00012de7b340004c79ecd000000000600f6d800018000123e7b341f6d80038f0
noncomputable def c1243tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b6d8f1be1f6df1bc6f805b638f1be1f6d8e3c6f805b601f1be1f6d807c6f87db638c63c1f6db6318f07db718c63c016df1bc6f8
noncomputable def c1243tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2159816677616) c1243tlll c1243tllr
noncomputable def c1243tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ded8f3d6400071bcf5901dfc6f3d640778e3cf590001ecf080400073d9e2505b718f1be1f6dc63c6f80000000c804003807cf59
noncomputable def c1243tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3bec38c79b4efb478de6d3bec01c79b4efb71b1e6d002cde379b4efb378de6d01ec000f9b400b0f8de6d3bec3e379b400b478de6d
noncomputable def c1243tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32151687001) c1243tlrl c1243tlrr
noncomputable def c1243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2159754331896) c1243tll c1243tlr
noncomputable def c1243trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3be7c6f14d8003fb3c79200003e7a878ef9807c5360000de78e08077800050e3bed18c79b4000006438200019e10e080038003792
noncomputable def c1243trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1df1e367c8ef9c79e56601de3e367c8077b78d9f2000f1e7a8f8ef98f9e5663be6d8f14d8ef9c63c536000ede7a8f8ef9b79e566
noncomputable def c1243trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029062247734) c1243trll c1243trlr
noncomputable def c1243trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3bec3e7b6acefb0e3cdab3becd8f36acefb463cdab01ec00036acefb007cdab000fc6f1fe800073d44830001cf52c7cefb71bcdab
noncomputable def c1243trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb479edd301dfcf2ad3c00b0f9edd3002cde7b74c077b78ab4f3bed1e7b6ac003800ab3f01de3e2ad3c077c78ab4f
noncomputable def c1243trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029508296107) c1243trrl c1243trrr
noncomputable def c1243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32199514610) c1243trl c1243trr
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029506801261) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0x8f3cde787cf7b3c8c78d8f071e71bc00f9cf66318b6311c63c6c4038c78d6f1a3e340018000), (unpackWindows 6 3 5 0xefb00f6002c03bc0038000), c1243t⟩
theorem c1243tlll_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tlll.values = true := by
  decide +kernel
theorem c1243tllr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tllr.values = true := by
  decide +kernel
theorem c1243tll_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2159816677616) c1243tlll c1243tllr (by decide +kernel) c1243tlll_closed c1243tllr_closed
theorem c1243tlrl_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tlrl.values = true := by
  decide +kernel
theorem c1243tlrr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tlrr.values = true := by
  decide +kernel
theorem c1243tlr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32151687001) c1243tlrl c1243tlrr (by decide +kernel) c1243tlrl_closed c1243tlrr_closed
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2159754331896) c1243tll c1243tlr (by decide +kernel) c1243tll_closed c1243tlr_closed
theorem c1243trll_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243trll.values = true := by
  decide +kernel
theorem c1243trlr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243trlr.values = true := by
  decide +kernel
theorem c1243trl_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029062247734) c1243trll c1243trlr (by decide +kernel) c1243trll_closed c1243trlr_closed
theorem c1243trrl_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243trrl.values = true := by
  decide +kernel
theorem c1243trrr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243trrr.values = true := by
  decide +kernel
theorem c1243trr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029508296107) c1243trrl c1243trrr (by decide +kernel) c1243trrl_closed c1243trrr_closed
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32199514610) c1243trl c1243trr (by decide +kernel) c1243trl_closed c1243trr_closed
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029506801261) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 5854947217
noncomputable def c1244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f033303fcf2fcc8cf2f03b332c334332c30403030c00c10334f32
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1244t⟩
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  decide +kernel
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 5854979217
noncomputable def c1245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc80fdc3f433203070c100c0c30f004c3d
noncomputable def c1245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0ff03803333cbcf2303b033
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1245t⟩
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  decide +kernel
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 5854987217
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c3040fd00c0c3003070fd
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003f00f303c033f3c8c0ef03b033
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 5854995217
noncomputable def c1247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f033303fcf2fcc8cf2f03b332c3f4332c30403030c00c103f4f32
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1247t⟩
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  decide +kernel
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 5918883217
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cb3323ccbf3203070c100c0c01f004332
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc33003f00f00cf033c038c0ef038c33
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 6174899217
noncomputable def c1249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdff343cd03370cdcf340c1c307cf000c0cf0000400d
noncomputable def c1249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc0e33cbcf2c0cf3323ccbc32c0c8c320ccbf32
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1249t⟩
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tl.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tr.values = true := by
  decide +kernel
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 6174907217
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2f0383cd0cc8cf23fc00c100c00f033c03c1
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3f333c3cf3f3ff3b033033bcce0f38333
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 6174915217
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2f0383cd0cc8cf23fc00c100c00f033c03c1
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3c0cfc3cf3f3ff38033c0cc00f
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 6174931217
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20f3433233c8ff000c033033c00c1
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc3cf3f3303f033fc3bcceff3b333
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 6174939217
noncomputable def c1253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00043010304ff000c0cf0f3c3ff0
noncomputable def c1253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323f37fcd00cbf0df03430d3c343cd
noncomputable def c1253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1253tll c1253tlr
noncomputable def c1253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0e3fcbff2f038cf20cc8f32fccbcf2
noncomputable def c1253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3f0f3ff3b033cccf3f3
noncomputable def c1253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1253trl c1253trr
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1253t⟩
theorem c1253tll_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tll.values = true := by
  decide +kernel
theorem c1253tlr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tlr.values = true := by
  decide +kernel
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1253tll c1253tlr (by decide +kernel) c1253tll_closed c1253tlr_closed
theorem c1253trl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253trl.values = true := by
  decide +kernel
theorem c1253trr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253trr.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1253trl c1253trr (by decide +kernel) c1253trl_closed c1253trr_closed
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 6174947217
noncomputable def c1254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3f3f3303f033f33bfcec3ccff20cc8cf2030403033c0ff00f37c0e
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1254t⟩
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  decide +kernel
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 6174955217
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc83cd0cc8cf23fc00c100c00f033c03c1
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3f0f3cfccc0fc0cc333fc3bcceff3b333
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 6174979217
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffd0ff4ffd33f43c1f0f7cfdf004ff0ffc0cf000c00f0f3c00c1
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0ff03cf0f003f0f3cfccc0f00cfcceff38c0e33c8ff2f03b033
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 6174987217
noncomputable def c1257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2f0383fd0cc8cf23fc00c100c0cf00fc03c1
noncomputable def c1257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3c3c3f3cfccc0fc0cc0f3f338fceff3b0f3
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1257t⟩
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  decide +kernel
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
