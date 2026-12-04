import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1160M : Machine 4 := unpackMachine4 1064769337
noncomputable def c1160tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc30330cccc0ffc333f003fc33ff000fc03f30cfcc33330000c0333003cc033f0
noncomputable def c1160tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f043fc10cf043cc1cf30733c1cc30400c10c304300103f30cfcccc0040cc1
noncomputable def c1160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1160tll c1160tlr
noncomputable def c1160trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff43ffdccff73cfd0cff40ffd333f730fd033f73f3dcc0f7333d0c3f43cfd
noncomputable def c1160trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ffb303330ff8ccfe00ff80ffe33cf8c33e03cf8c03e300c8003e00cf8c0fe
noncomputable def c1160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c1160trl c1160trr
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1160t⟩
theorem c1160tll_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tll.values = true := by
  decide +kernel
theorem c1160tlr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tlr.values = true := by
  decide +kernel
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1160tll c1160tlr (by decide +kernel) c1160tll_closed c1160tlr_closed
theorem c1160trl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trl.values = true := by
  decide +kernel
theorem c1160trr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trr.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c1160trl c1160trr (by decide +kernel) c1160trl_closed c1160trr_closed
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 1064777337
noncomputable def c1161t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33033003f80cfe300c800fd033f4003e0c0f400c100f04c0cc000c033300c004333d
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1161t⟩
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161t.values = true := by
  decide +kernel
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 2344641357
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c073013c070cc00c30300330c01
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f03e30cf0f2330703203c803e
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 3624641357
noncomputable def c1163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc0700100c00ccc330c01
noncomputable def c1163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e30cc0f2c304032c0cb0f2
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1163t⟩
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tl.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tr.values = true := by
  decide +kernel
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 4904641357
noncomputable def c1164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f00f8c3303cb0c1c0cb0f23c04301cc070cc00c00cc30040c1
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1164t⟩
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  decide +kernel
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 8744641357
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc07001300430103330cc00c000cc030001
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc3c803e30cf03203070c100c80f2
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 11304641357
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f03e30cf0f2c0c80f200f80c1cc04f01300403003330cc0c070c1
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 16424641357
noncomputable def c1167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc04c0100c00ccc333c01
noncomputable def c1167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e30cc0f203070c1c0cb0f2
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1167t⟩
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tl.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tr.values = true := by
  decide +kernel
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 21544641357
noncomputable def c1168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f00f8c3303cb0c1c0cb0f23c04301cc070cc00c00cc30040c1
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1168t⟩
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  decide +kernel
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 1064649377
noncomputable def c1169tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf30ccc0f300cc00c3030c0330cc
noncomputable def c1169tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34c0d3334cc130040c1c304fc1
noncomputable def c1169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1169tll c1169tlr
noncomputable def c1169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcfc33cff8c3333cf33ec0f833e3cc8c320ccb33200fb0fe
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1169t⟩
theorem c1169tll_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tll.values = true := by
  decide +kernel
theorem c1169tlr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tlr.values = true := by
  decide +kernel
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1169tll c1169tlr (by decide +kernel) c1169tll_closed c1169tlr_closed
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tr.values = true := by
  decide +kernel
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 1064657377
noncomputable def c1170tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc013f30001c0043cc00c00ccc3333cc
noncomputable def c1170tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30340cdc33400dc304cc13f0700d
noncomputable def c1170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1170tll c1170tlr
noncomputable def c1170trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303eccc8f3200fb032cf34fcd00c8332
noncomputable def c1170trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fccc33ccfb0fecff8cf3
noncomputable def c1170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1170trl c1170trr
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1170t⟩
theorem c1170tll_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tll.values = true := by
  decide +kernel
theorem c1170tlr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tlr.values = true := by
  decide +kernel
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1170tll c1170tlr (by decide +kernel) c1170tll_closed c1170tlr_closed
theorem c1170trl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170trl.values = true := by
  decide +kernel
theorem c1170trr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170trr.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1170trl c1170trr (by decide +kernel) c1170trl_closed c1170trr_closed
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 1064665377
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3334fcd3f070c13304c0d30073cc3f330cc00c00cc0f300c1
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cf3fe30cfcf3ccfb03e0cf8f320ccb33200fb0fe
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 1064689377
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300d0cf0733c10c30730010030730c1ccf3330cc0cf30c0cc000c0c00c0c3303001
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0ccf0f3303f80f3e33cfb303300cf8003e300f833320c0cb3032cccc8c33e
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 1064697377
noncomputable def c1173t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f3303fb3033000f8c0320ccc80f3e3003400c10cf0433cc000c0c0cc0c007300d
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1173t⟩
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  decide +kernel
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 1064705377
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3334fcd3f070c13304c0d30073cc3f330cc00c00cc0f300c1
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cf3fe30cfcf3ccfb03e0cf8f320ccb33200fb0fe
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 1064729377
noncomputable def c1175tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff303cccf30fcc03330cc00c3c30f033ccc
noncomputable def c1175tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7fc130f4cfd3307cc1f0040c1c304fc1
noncomputable def c1175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1175tll c1175tlr
noncomputable def c1175trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfb03e30fbc3e3ccbf32c0c8332ccc803e
noncomputable def c1175trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fe3cfbf3ec3f8c33
noncomputable def c1175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1175trl c1175trr
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1175t⟩
theorem c1175tll_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tll.values = true := by
  decide +kernel
theorem c1175tlr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tlr.values = true := by
  decide +kernel
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1175tll c1175tlr (by decide +kernel) c1175tll_closed c1175tlr_closed
theorem c1175trl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175trl.values = true := by
  decide +kernel
theorem c1175trr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175trr.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1175trl c1175trr (by decide +kernel) c1175trl_closed c1175trr_closed
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 1064737377
noncomputable def c1176tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c013f33fcc30043cc00c00ccc3333cc
noncomputable def c1176tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f4fc1c304cc1f307fc1
noncomputable def c1176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1176tll c1176tlr
noncomputable def c1176trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33efcc803ec0fb332fff70320cc8f32
noncomputable def c1176trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fe3cfbf3ec3f8c33
noncomputable def c1176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1176trl c1176trr
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1176t⟩
theorem c1176tll_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tll.values = true := by
  decide +kernel
theorem c1176tlr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tlr.values = true := by
  decide +kernel
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1176tll c1176tlr (by decide +kernel) c1176tll_closed c1176tlr_closed
theorem c1176trl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176trl.values = true := by
  decide +kernel
theorem c1176trr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176trr.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1176trl c1176trr (by decide +kernel) c1176trl_closed c1176trr_closed
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 1064745377
noncomputable def c1177tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc01f0073cc3f33fcc3333ccc00c00ccc3303cc
noncomputable def c1177tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff7c3d33f7cfd3f07fc1c304cc1f304c3d
noncomputable def c1177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1177tll c1177tlr
noncomputable def c1177trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e3cfb03ef0f833e3ccbf32f0c8332ccc803e
noncomputable def c1177trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3fff8c33c3fbcfecffbc33
noncomputable def c1177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1177trl c1177trr
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1177t⟩
theorem c1177tll_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tll.values = true := by
  decide +kernel
theorem c1177tlr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tlr.values = true := by
  decide +kernel
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1177tll c1177tlr (by decide +kernel) c1177tll_closed c1177tlr_closed
theorem c1177trl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177trl.values = true := by
  decide +kernel
theorem c1177trr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177trr.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1177trl c1177trr (by decide +kernel) c1177trl_closed c1177trr_closed
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 1064753377
noncomputable def c1178tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c1ccf0430c1cc00400c1cc30433ccccf3030cc000c0c0cccc3303001
noncomputable def c1178tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0333c3ccc0fe03cf8cf3ecc0ccc03e00cfb3332300c83332000f8c33e
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1178t⟩
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tl.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tr.values = true := by
  decide +kernel
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 1064769377
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f4ffd3f070c13304c3d30073cc3f330cc00c00cc0f300c1
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cf3fe30cfcf3ccfb03e0cf8f320ccb33200fb0fe
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 1064777377
noncomputable def c1180tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13f30c0103043cc00c00ccc3333cc
noncomputable def c1180tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff70fd33f4c3d0f073c13f040fd
noncomputable def c1180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1180tll c1180tlr
noncomputable def c1180trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333e00fb03e0cfb3323ff70320cc8f32
noncomputable def c1180trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fccc33c3f83fecff8cf3
noncomputable def c1180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1180trl c1180trr
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1180t⟩
theorem c1180tll_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tll.values = true := by
  decide +kernel
theorem c1180tlr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tlr.values = true := by
  decide +kernel
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1180tll c1180tlr (by decide +kernel) c1180tll_closed c1180tlr_closed
theorem c1180trl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180trl.values = true := by
  decide +kernel
theorem c1180trr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180trr.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1180trl c1180trr (by decide +kernel) c1180trl_closed c1180trr_closed
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 1064785377
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303233f4ffd3f070c13304c3d30073cc3f330cc00c00cc0f300c1
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff330cc3fecff8cf303f833eccf803eccc8f32c0fb0fe
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 1064649397
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c1cc30403c1003043001cc00430c103330ccf030330c0f0000c0c030033c0cccc
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3333300ccc3333333f8c0fe033fb3033300f8c032000f8330d0c037300dccc3400fe
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 1064657397
noncomputable def c1183tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc004c0010c004cccc033330ccc0000700cccf3c000cc333c00030033c30cf00f3c0c0cc
noncomputable def c1183tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300dccf04000d30f0403c1c0f0433c10f3040cc13330430c1c0304c0c1cc3073cc1
noncomputable def c1183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1183tll c1183tlr
noncomputable def c1183trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300f8003ec00fb003230f340032300c803cd033370ccd00334030d0cc37330dc033703cd
noncomputable def c1183trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3333330ccc333300ccc3033cc0cf0333c33f8c0fe033f800fec0cf8c33ec03f8ccfe
noncomputable def c1183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1183trl c1183trr
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c1183t⟩
theorem c1183tll_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tll.values = true := by
  decide +kernel
theorem c1183tlr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tlr.values = true := by
  decide +kernel
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1183tll c1183tlr (by decide +kernel) c1183tll_closed c1183tlr_closed
theorem c1183trl_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183trl.values = true := by
  decide +kernel
theorem c1183trr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183trr.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1183trl c1183trr (by decide +kernel) c1183trl_closed c1183trr_closed
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 1064689397
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1068c8040024a1282c01160000804000000320122c80025c7000225cd82c00000000600000360d18000012834600002361282c
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4250693590e000120c045812e6930000e6c1a4c002360d58e011709424d48b20000382000800016380024a0d58e
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18716756277) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2509361284a0e6c00974a0d6c1a97340048000), (unpackWindows 4 3 5 0x11645900020000), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18716756277) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 1064697397
noncomputable def c1185tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x45800020100189a4e9100064e93a440018fb4e9108b20009a1c000000006000004e8f1800000fb3c600002268fb2c
noncomputable def c1185tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x45d274d3d00093a6b0b40023edac2d011604d34f40005b586110001478c80400059e320100014d61844002269ac2d
noncomputable def c1185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1185tll c1185tlr
noncomputable def c1185trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x63eda8e20008fb3d638006269a8e200193a6a388002268f58e011747db4f48b20000382000800016380024e8f58e
noncomputable def c1185trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x32347da7ac0c8d2749eb032369d27ac0005a747b3011604d1e4c00051f6793000149d1ecc0c881349eb
noncomputable def c1185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1529947882627) c1185trl c1185trr
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18751114557) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xfb6a74d269aa3ed69d293a01347da73a4d349becf9d1e9a3c0048000), (unpackWindows 5 3 5 0xc011645900020000), c1185t⟩
theorem c1185tll_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tll.values = true := by
  decide +kernel
theorem c1185tlr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tlr.values = true := by
  decide +kernel
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1185tll c1185tlr (by decide +kernel) c1185tll_closed c1185tlr_closed
theorem c1185trl_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185trl.values = true := by
  decide +kernel
theorem c1185trr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185trr.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1529947882627) c1185trl c1185trr (by decide +kernel) c1185trl_closed c1185trr_closed
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18751114557) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 1064769397
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf04300100304c0cc000c00cf0003300ccc
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccf303300ccc00fe0ccf4c032000f80cfe
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 1064777397
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333d0030403c10c0f40ccc000c00cf0303303001
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccf303300ccc00fe033f4c032000f80cfe
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 1064785397
noncomputable def c1188t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccf303300ccc00fe300c8003e033f8303d0030403c1033300030033c0c0cc0c004333d
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1188t⟩
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188t.values = true := by
  decide +kernel
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 1064689437
noncomputable def c1189tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c03cf00fcc33f300c3c03330cccc0f030000c3303000cc00f30
noncomputable def c1189tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c1cc3043001cc00400c100cf0c33c300f3303c330f0c0fc
noncomputable def c1189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c1189tll c1189tlr
noncomputable def c1189trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3334cccd3033430cdcc337300dccc3433c10f3073cc1ccf073f0d
noncomputable def c1189trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccfecc0cc0f3e33cf8c0fe300f8033e30f34c032000f8c33e
noncomputable def c1189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1189trl c1189trr
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1189t⟩
theorem c1189tll_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tll.values = true := by
  decide +kernel
theorem c1189tlr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tlr.values = true := by
  decide +kernel
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c1189tll c1189tlr (by decide +kernel) c1189tll_closed c1189tlr_closed
theorem c1189trl_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189trl.values = true := by
  decide +kernel
theorem c1189trr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189trr.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1189trl c1189trr (by decide +kernel) c1189trl_closed c1189trr_closed
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
