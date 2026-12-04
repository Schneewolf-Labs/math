import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part078
noncomputable def c1091M : Machine 4 := unpackMachine4 1333287487
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc73c003f30c00003000cc003c0
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0fe303cc3e0cc4f3103c8f3e
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 5237287487
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f003303cc3e33cbcf2f0f80f200c703133f000003f30fcf3f30f2
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 5621287487
noncomputable def c1093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c83313cc403100003c003f0c31
noncomputable def c1093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f3c3303f3033cf80fec00f0c3
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1093t⟩
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tl.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tr.values = true := by
  decide +kernel
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 6261287487
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8cf13fc403100003c003f0331
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f3f3303f3333cf83fec0cf0f3
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 7797287487
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c403c03f0031c3003c00003000cc033c0
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f300cf03303cf3e3cc40f230f80fe
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 14133295487
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc003f3cc00f033c0cc03f000003000f0030c0
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcc3e3cf80fe3034f0d30c43313cc40f2
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 14133343487
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30340f230f80310003c0003f000d
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 14133351487
noncomputable def c1098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcf3e30fc03e3c340f230f833103f00310300000f003f00f300c0d
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1098t⟩
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  decide +kernel
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 14133415487
noncomputable def c1099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f230f80310003c0003f0c3d
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1099t⟩
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  decide +kernel
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 14133423487
noncomputable def c1100tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22f8dd777acabe375ddeb22f881177acabe2045deb013a81177ac000175b66722f880004200000000040013a800040800000136672af88000420
noncomputable def c1100tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f178008bc59d5e0022f162f8dd775bdabe375dd6f413add775bd8be2045d6f6af881175bd00000008a0400022eb2810000bbaca0413a81175bd
noncomputable def c1100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84520957868) c1100tll c1100tlr
noncomputable def c1100trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5d65382000e0009a58009a2ebbd50026bbaef5400000453820000045d7340005d775cd9d5e8baef15f17aeebbc59d5ebbaef140098008bd5
noncomputable def c1100trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9d5ebbae37df17a2eb8df9d5e8bae37df17aeeb8df0026bbaeaddf1780088df000ebbada580098002ab700268baeade75780088df
noncomputable def c1100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 976139926) c1100trl c1100trr
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136648629189) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x175dc08baeeb45d600200010000), (unpackWindows 7 3 5 0x9d4009d5f18be33abdf178000), c1100t⟩
theorem c1100tll_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tll.values = true := by
  decide +kernel
theorem c1100tlr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tlr.values = true := by
  decide +kernel
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84520957868) c1100tll c1100tlr (by decide +kernel) c1100tll_closed c1100tlr_closed
theorem c1100trl_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100trl.values = true := by
  decide +kernel
theorem c1100trr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100trr.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 976139926) c1100trl c1100trr (by decide +kernel) c1100trl_closed c1100trr_closed
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136648629189) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 14133431487
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7fc003f3cc00003c00fc003c0
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0fe30fcc3e30f4f3d03c8f3e
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 15413295487
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc30ff003c8303e0c3f800313c0c400fc00003c00000ff0f00d
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 15413359487
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fc0f230f8cfe00c7c3100000fc0ff3c0d
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 15413375487
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7ffc00c43fc0003c0003f0ffc
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33fccfef0f40f230fbcfe
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 15413439487
noncomputable def c1105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fc0f230f8cfe00c7c3100000fc0ff3c3d
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1105t⟩
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  decide +kernel
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 18037287487
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f031003cbf3fc000c4f03100ff033fc00003c000003f0f3fc
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fcf03ffc0fc30ff3c00ff0030c3f8f0fefc3f8303f
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 18485287487
noncomputable def c1107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30fbc0300c400003f00f2
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1107t⟩
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  decide +kernel
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 18741287487
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffc3333fbcfe30fc0f200c7c313ff000003f03fcfff0c3e
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 19125287487
noncomputable def c1109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff0cccfef3f8c3f03cbffc00c43fc00000fc3ff0c3e
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1109t⟩
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  decide +kernel
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 24437287487
noncomputable def c1110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0f200000fc00c4c3e
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1110t⟩
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  decide +kernel
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 24885287487
noncomputable def c1111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f80f233c8ff23ff003100000fc33f0332
noncomputable def c1111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffff83c330fccff
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1111t⟩
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tl.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tr.values = true := by
  decide +kernel
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 25077287487
noncomputable def c1112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3f303c8c3e3ff000003f0cfc00c4c3f
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1112t⟩
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  decide +kernel
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 181311587
noncomputable def c1113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf83c300f8c3e0cf833103340fc00000c000c40f2
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1113t⟩
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  decide +kernel
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 181391587
noncomputable def c1114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c3e00c400003f00fd
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1114t⟩
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  decide +kernel
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 4149287587
noncomputable def c1115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c0cf30f833e3cf833103c80fc00000c000c403e
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1115t⟩
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  decide +kernel
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 10549287587
noncomputable def c1116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3c3033fcfe30fbc3efff8cf20cc80f23ff000003f0cfc00c4ff2
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1116t⟩
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  decide +kernel
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 14389287587
noncomputable def c1117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e0f0c0310000c3c03f00f2
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1117t⟩
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  decide +kernel
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 1845287587
noncomputable def c1118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fffe0f0fc3e3fc8c3ef3f80f200c43320ff000003f0cfc3ff0cf2
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1118t⟩
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  decide +kernel
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 4405287587
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c83310cc80f233f0ffc00003c003f0031
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3fefff83c3fcf80fe30fbc3e3cfbcfe
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 5685287587
noncomputable def c1120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf320c0c8f032fc0c800310000000fc0cff00032
noncomputable def c1120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0003c00cf00f3c00030cfc8303e3c3f803c3
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1120t⟩
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tl.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tr.values = true := by
  decide +kernel
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 8245287587
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf200c433203c8cfc000030003f0ffc
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffe0f0ff3e30fbc3e3cfbcfe
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 9525287587
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20cc433203c8ffc00000fc33f0031
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffe0f0ff3e30fbc3e3cfbcfe
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 10805287587
noncomputable def c1123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffff83c3f0f8ff230fbcfe03c80310cc8cfc00000fc3ff0cf2
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1123t⟩
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  decide +kernel
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 12085287587
noncomputable def c1124tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32fff003100cbcfc00000fc33f0ffc
noncomputable def c1124tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbcf23fc80f20cc8f32fcc8cf2
noncomputable def c1124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1124tll c1124tlr
noncomputable def c1124trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0fcfef0f8f3efcfbffe
noncomputable def c1124trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cf0f303fc0f0c3ff0f
noncomputable def c1124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1124trl c1124trr
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1124t⟩
theorem c1124tll_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tll.values = true := by
  decide +kernel
theorem c1124tlr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tlr.values = true := by
  decide +kernel
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1124tll c1124tlr (by decide +kernel) c1124tll_closed c1124tlr_closed
theorem c1124trl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124trl.values = true := by
  decide +kernel
theorem c1124trr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124trr.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1124trl c1124trr (by decide +kernel) c1124trl_closed c1124trr_closed
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 14645287587
noncomputable def c1125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffff83c3f0f8ff230fbcfe03c80310cc8cfc00000fc3ff0cf2
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1125t⟩
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  decide +kernel
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 17205287587
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf200c433203c83fc00000fc33f0ffc
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0f0fcfe30fbc3e33f8ffe
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 18485287587
noncomputable def c1127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc80310cc80f2f3f0ffc00000fc33f3ffc
noncomputable def c1127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff00c3c3f0fbcfefffbc3f
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1127t⟩
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tl.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tr.values = true := by
  decide +kernel
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 21045287587
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c43310cc8cfc00003c003f0ffc
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fbffe0f0cf3e3fc8c3ef0fbf3e
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 22325287587
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c83f10cc80f20ff0ffc00000fc33f0031
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ffbffe0f0ccfe3fc8c3ef0fbcfe
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 23605287587
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf200c433203c83fc00000fc33f0ffc
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ffbffe0f0ccfe3fc8c3ef0fbcfe
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 24885287587
noncomputable def c1131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffff83c3f0f8ff230fbcfe03c80310cc8cfc00000fc3ff0cf2
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1131t⟩
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  decide +kernel
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 10997287587
noncomputable def c1132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffff83f3f0f8ff230fbcfe03c80310cc8cfc00000fc3ff0cf2
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1132t⟩
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  decide +kernel
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 821303587
noncomputable def c1133tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c334c00df003430cdf03f000310000000fc303f30031
noncomputable def c1133tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f300fcc33f33cfcc303e003c8c0f2f03cb303e
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1133t⟩
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133tl.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133tr.values = true := by
  decide +kernel
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 821311587
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f2c0f8c3e00c430d0000cc003f0ccd
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 2229287587
noncomputable def c1135tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccf0303cccf30c00003000cc003c0
noncomputable def c1135tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3130c7c310cc7ffc0ff33fc3ff0031
noncomputable def c1135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1135tll c1135tlr
noncomputable def c1135trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f3f8cf3f3cc0fe03c8c3e3cf8cfe
noncomputable def c1135trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccfffcfc0ffc3fccf
noncomputable def c1135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1135trl c1135trr
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1135t⟩
theorem c1135tll_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tll.values = true := by
  decide +kernel
theorem c1135tlr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tlr.values = true := by
  decide +kernel
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1135tll c1135tlr (by decide +kernel) c1135tll_closed c1135tlr_closed
theorem c1135trl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135trl.values = true := by
  decide +kernel
theorem c1135trr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135trr.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1135trl c1135trr (by decide +kernel) c1135trl_closed c1135trr_closed
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 15029287587
noncomputable def c1136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e0fcc0310003c3c03f00f2
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1136t⟩
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  decide +kernel
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 1080495287
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccc0f33cf80f230f80330cc430c00c43c000000c000300cd
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 15160519207
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34fc000c43310300cc00000c003c003c0
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0f30fcc03f3cf803303340f230f8333
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 15416519207
noncomputable def c1139tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6c9a02ddf26b2680b77c90000fbae07400001377c1000177ddf0410a80004890000012e076b26800028100000000401b26800028100000008a0400026eb81d
noncomputable def c1139tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b26beef95dac9afbbe575b2696ef95dac9a5bbe57410a96ef95d6c9a0016576b26800595d6c9b77ddf26b26ddf77c9042b77ddf2410a800995d
noncomputable def c1139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71538800585) c1139tll c1139tlr
noncomputable def c1139trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe04dd6f8003ddf75be85645bbeeda4d93eefbb68564fbbeeda4d90005bb685640016ed80003eef38200000114e0800026ef382000e000965a4d916efbb6
noncomputable def c1139trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24d95df76bf856577ddafc0085df7aaf936402ddafe15900b76bf85640001a9c0080002aaf00205bbef580083eefbd693640001a5c0080137aaf
noncomputable def c1139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2147523542) c1139trl c1139trr
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71604042077) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5df7026e02ddf7796ef001200140010000), (unpackWindows 7 3 5 0x85615949b200215935b268000), c1139t⟩
theorem c1139tll_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tll.values = true := by
  decide +kernel
theorem c1139tlr_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tlr.values = true := by
  decide +kernel
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71538800585) c1139tll c1139tlr (by decide +kernel) c1139tll_closed c1139tlr_closed
theorem c1139trl_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139trl.values = true := by
  decide +kernel
theorem c1139trr_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139trr.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2147523542) c1139trl c1139trr (by decide +kernel) c1139trl_closed c1139trr_closed
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71604042077) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 18040519207
noncomputable def c1140tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdcfc4ff1ffc4c31f0c40310003000c0c43f1
noncomputable def c1140tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff233cbcf20fcbfcd03cb3cdf3343cd3f370f2
noncomputable def c1140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1140tll c1140tlr
noncomputable def c1140trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03cff8ffefff8cfef3f80fe30fbc3ec3f83fe
noncomputable def c1140trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffc0fcc3ff0fccff
noncomputable def c1140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c1140trl c1140trr
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1140t⟩
theorem c1140tll_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tll.values = true := by
  decide +kernel
theorem c1140tlr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tlr.values = true := by
  decide +kernel
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1140tll c1140tlr (by decide +kernel) c1140tll_closed c1140tlr_closed
theorem c1140trl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trl.values = true := by
  decide +kernel
theorem c1140trr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trr.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c1140trl c1140trr (by decide +kernel) c1140trl_closed c1140trr_closed
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 248559207
noncomputable def c1141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f8303033400000c40f2
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1141t⟩
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  decide +kernel
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 1592559207
noncomputable def c1142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c0f200000310334c3e
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1142t⟩
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  decide +kernel
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 14392559207
noncomputable def c1143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fcc3e000c30300340cd0000c0000c40f2
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1143t⟩
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  decide +kernel
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 8568559207
noncomputable def c1144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc30ff0f8f3efcf80f233c80cd00000313334c3e
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1144t⟩
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  decide +kernel
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 21368559207
noncomputable def c1145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc33f3cf8c3ef0fbf3e03c80cd333403100000c00cc4cf2
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1145t⟩
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  decide +kernel
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 15032559207
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23037c0d03340310000c00f00000d
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc33300ccc33f0cccf3
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 120575287
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc3ef0f8cf203cb0f2f3c8cfd03f70fd00c40003033c0cc0c7cfd
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 440575287
noncomputable def c1148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300303f40f230f80310000c00303003d
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1148t⟩
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  decide +kernel
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 1080575287
noncomputable def c1149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303303f40f230f80310000cc0303033d
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1149t⟩
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  decide +kernel
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 568575487
noncomputable def c1150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c400030f00fd
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1150t⟩
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  decide +kernel
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 1336599287
noncomputable def c1151tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d3b0119a44b4ec0466911d470119a44b51c046691013b0119a44b51c0001081d3b00004200000000040013b0000408751c0001082d3b0000420
noncomputable def c1151tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d47010d9adb51c04366b4000473128100000136674000662d99db4ed98e69100000002281b51d98e691013b6639a4474ed98e69100002331281
noncomputable def c1151tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2012030933572) c1151tlll c1151tllr
noncomputable def c1151tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28ea2331cb99da88cc72e6d3b662d9ada3a800232e676a0008cb9b51d98b66b413b662d9ad74ec04366b6d3b010d9ad751d98b66b5d3b662d9ad
noncomputable def c1151tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2769c731cd900000114e0a769a331cd900271cc73668e9c731cd99da60023364009a331cd99da91cc72e40098008cd9a3a600233668e9a331cd9
noncomputable def c1151tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2811667619001) c1151tlrl c1151tlrr
noncomputable def c1151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84558272941) c1151tll c1151tlr
noncomputable def c1151trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x66398ce751d98e633813b01198ce74ec046633ad3b01198ce00000466339d4701198ce000e0009a58003a331696000f1cc5a5ad4701198ce
noncomputable def c1151trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d4766395d204ed98e5749d3b01195d2b4ec0465749d4766395d2751c046574ad4701195d204ed98e6339d3b66398ceb4ed98e633813b01195d2
noncomputable def c1151trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3111542560974) c1151trll c1151trlr
noncomputable def c1151trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x27698008b3700268cc6cde765c7316e60026000acde8e98008b37a3968cc5b9a765a3316e6b4ed98e574a8e580086e69d960021b9a8e5c7316e6
noncomputable def c1151trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9da91cc5d9e8ea23317679da88cc5d9e8ea47317679da71cc6cde8ea00087679da68cc6cdc009c731b37a3a71cc6cde76a0008767
noncomputable def c1151trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2811495652151) c1151trrl c1151trrr
noncomputable def c1151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008809706962) c1151trl c1151trr
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107107202) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x198e408cc731466200200010000), (unpackWindows 11 3 5 0x169d9d3b02769da94752769d1d300276a39d470000), c1151t⟩
theorem c1151tlll_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tlll.values = true := by
  decide +kernel
theorem c1151tllr_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tllr.values = true := by
  decide +kernel
theorem c1151tll_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2012030933572) c1151tlll c1151tllr (by decide +kernel) c1151tlll_closed c1151tllr_closed
theorem c1151tlrl_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tlrl.values = true := by
  decide +kernel
theorem c1151tlrr_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tlrr.values = true := by
  decide +kernel
theorem c1151tlr_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2811667619001) c1151tlrl c1151tlrr (by decide +kernel) c1151tlrl_closed c1151tlrr_closed
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84558272941) c1151tll c1151tlr (by decide +kernel) c1151tll_closed c1151tlr_closed
theorem c1151trll_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151trll.values = true := by
  decide +kernel
theorem c1151trlr_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151trlr.values = true := by
  decide +kernel
theorem c1151trl_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3111542560974) c1151trll c1151trlr (by decide +kernel) c1151trll_closed c1151trlr_closed
theorem c1151trrl_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151trrl.values = true := by
  decide +kernel
theorem c1151trrr_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151trrr.values = true := by
  decide +kernel
theorem c1151trr_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2811495652151) c1151trrl c1151trrr (by decide +kernel) c1151trrl_closed c1151trrr_closed
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008809706962) c1151trl c1151trr (by decide +kernel) c1151trl_closed c1151trr_closed
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107107202) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 1336599487
noncomputable def c1152tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13b6579ac400000008a05d576579aacb55d95e6ab013b0119ac4b55c0001081d570119aac0000000040013b0000408755c0001082d570119aac
noncomputable def c1152tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x98008cd900268caf36676aa32bcb9abaabcaf2e676aaf2bcb9abaa00232e676a8008cb90000bcc4a04000004d99d000198b6676aeaa32bcb9
noncomputable def c1152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36901505) c1152tll c1152tlr
noncomputable def c1152trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13b01195d6755d95e575800065798ce755c046575ad5701195d6000e8cc5a58003af3169600000114e080006625382000e0009a5800001198ce
noncomputable def c1152trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9daabcadd9eaeaa32b7679daa8cadd9eaeaaf2b7670026bcc6cdeaea800876704ed95e57580098002b3700268cc6cde76a8008767
noncomputable def c1152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3115836741078) c1152trl c1152trr
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2599599321) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x65790232bcc5198af2b465600200010000), (unpackWindows 7 3 5 0x9da76ad5d500276ab9d570000), c1152t⟩
theorem c1152tll_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tll.values = true := by
  decide +kernel
theorem c1152tlr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tlr.values = true := by
  decide +kernel
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36901505) c1152tll c1152tlr (by decide +kernel) c1152tll_closed c1152tlr_closed
theorem c1152trl_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152trl.values = true := by
  decide +kernel
theorem c1152trr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152trr.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3115836741078) c1152trl c1152trr (by decide +kernel) c1152trl_closed c1152trr_closed
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2599599321) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 5240599207
noncomputable def c1153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f003303cc3e33cbcf2f0f80f233f7cfd03f400000c7031c3f70f2
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1153t⟩
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  decide +kernel
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 14648599207
noncomputable def c1154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c8c3ef00cc3d0003c0000c40fd
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1154t⟩
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  decide +kernel
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 15480599207
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd03c83fd03f7cfd3ff7c310fc4031000300030c7c3d
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffef00ccfe30f80fef3f8c3f
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 16120599207
noncomputable def c1156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf0f40fd0ff7c310003c0000c4c3d
noncomputable def c1156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33ffcfe03c8c3e33fbc33
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1156t⟩
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tl.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tr.values = true := by
  decide +kernel
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 18040599207
noncomputable def c1157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f20ff4ffdfff7c310fc4031000300030c40fd
noncomputable def c1157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbc0303f8cfef3f8c3f
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1157t⟩
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tl.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tr.values = true := by
  decide +kernel
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 120639267
noncomputable def c1158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43f103f403100000cc0f300f1
noncomputable def c1158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe3ff80fe0fc803e30f8cfe
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1158t⟩
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tl.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tr.values = true := by
  decide +kernel
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 120639467
noncomputable def c1159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c3e00c400003f00fd
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1159t⟩
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  decide +kernel
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 8248639207
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23ff433203c80fd000030000c4cfd
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffe0f0ff3e30fbc3e3cfbcfe
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 21048639207
noncomputable def c1161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf233f4ffd0cc833100003c000c40fd
noncomputable def c1161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fbffe0f0cf3e3fc8c3ef0fbf3e
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1161t⟩
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tl.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tr.values = true := by
  decide +kernel
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 760639267
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc4ff103f40310000ccc3f30cf1
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ffb3fe3ffb0fe0fcb03e30f8cfe
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 1343015427
noncomputable def c1163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30f8f3e0cf433100f40f20cf0cc000f0f000000c000300031
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1163t⟩
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  decide +kernel
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 1343023427
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f100c40f13ff3cfc0ff3ffc03f0c3cf0f3c000000c0000f0cfc
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3ff80cf30f80f20fc8cfe3ff7cfd0ff40fd30f7c3d33f7ffd
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 1598887447
noncomputable def c1165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f80fe0f0cc31000003c00c40f2
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1165t⟩
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  decide +kernel
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 1726887447
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c3fe0f0cf3e03c8c3e03f8cf130c4f310cf00000c0003c00c4ff1
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 1790887447
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c3fe0f0cf3e03c8c3e03f8cf10cc4f3100c400000f033c30c4ff1
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 2238887447
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf230f80f2c3c8cf200c7031000003cc0f0c31
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfcfccff303fb0fe0fcfff3
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 2366887447
noncomputable def c1169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c310cc433c00003c000f0031
noncomputable def c1169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3fe0fccf3e3fc40f230f80fe
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1169t⟩
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tl.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tr.values = true := by
  decide +kernel
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 2366887487
noncomputable def c1170tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fc03cf000fc303f0003c00000c00003f00c03c
noncomputable def c1170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f800f2033cb303133ff000310c0c40f31
noncomputable def c1170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1170tll c1170tlr
noncomputable def c1170trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f3ccfcf3033003f8c0fe0c0cc03f3
noncomputable def c1170trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f33cf0ff3c0ccfcc03c00cfcc33c33cf
noncomputable def c1170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c1170trl c1170trr
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c1170t⟩
theorem c1170tll_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tll.values = true := by
  decide +kernel
theorem c1170tlr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tlr.values = true := by
  decide +kernel
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1170tll c1170tlr (by decide +kernel) c1170tll_closed c1170tlr_closed
theorem c1170trl_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170trl.values = true := by
  decide +kernel
theorem c1170trr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170trr.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c1170trl c1170trr (by decide +kernel) c1170trl_closed c1170trr_closed
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 3006983207
noncomputable def c1171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c3fe0f0cf3e03c8c3e03f803d33c4ff130c40000c000313cc433d
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1171t⟩
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  decide +kernel
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 3646983207
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc4f3133c4c3100003c000c4331
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3fe0fccf3e0cf40f230f80fe
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 5887023207
noncomputable def c1173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c03330f8cfe003c03d03c80310000c0003c43f2
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1173t⟩
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  decide +kernel
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 10366887247
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff230f8cf20cc80f20fc833103c430c000000c00c43f1
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf030c0cf333fcfe3ffbf3e0cf8f3e33fbffe
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 10366887327
noncomputable def c1175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf030c0cf3cfbc3e0cfbf3e33c833203c830c000000c00c4c3e
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1175t⟩
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  decide +kernel
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 10366887527
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c83310cc833c00000c000f0031
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0c3033cf3e30fbc3e0cfbf3e
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 10430895207
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2003430d0cc803100003000300331
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0c3033cf3e30fbc3e0cfbf3e
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 10430935207
noncomputable def c1178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf030c0cf3cfbc3e0cfbf3e33c833203c800d00000310c34c3e
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1178t⟩
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  decide +kernel
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 10430975207
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200f433d0cc8cc00000c003c00031
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0c3033cf3e30fbc3e0cfbf3e
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 10431015207
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c833d0cc833100000c000c403d
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0c3033cf3e30fbc3e0cfbf3e
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 10686887207
noncomputable def c1181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccffcf833e3cf80c330f80f233c803100003000ccbc3e
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1181t⟩
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  decide +kernel
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 10750887207
noncomputable def c1182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccffcf833e3cf80c330f80f233c833100000310ccbc3e
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1182t⟩
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  decide +kernel
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 11006887247
noncomputable def c1183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf233cb0f1cfc433200c70310000c0c3c33331
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fffe03cc0cf3cfbf3e30fbc3e0cfbcfe
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1183t⟩
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tl.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 11006887327
noncomputable def c1184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c0f3033cf3ef0f833efcf8cf20cc80f23c300000030c0c00c4c3e
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1184t⟩
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  decide +kernel
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 11006887447
noncomputable def c1185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff230f80f2ffc433233cbc31fcc4f3c0000c3c00c7cf1
noncomputable def c1185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf03cc0cf333fcfe3ffbf3e0cf8f3e33fbffe
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1185t⟩
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tl.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tr.values = true := by
  decide +kernel
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 11006887527
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc83310cc80f23cf00fc00003c030f0031
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0f3033cccffcfbcfef0f833e3cfbffe
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 11070975207
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf230f4f3d0ccbcc00003c00fc00031
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f3033cf3e30fbc3e0cfbf3e
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 11326887207
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c8cf23fc833100003c000c4332
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc0cf333fcfe0cf8f3efcfbffe
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 11390887207
noncomputable def c1189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cf83f23fc8c3e0cc80f200000310fc4cf2
noncomputable def c1189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf3ffbffefcf8cfef3f80f3
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1189t⟩
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tl.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tr.values = true := by
  decide +kernel
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 12286951207
noncomputable def c1190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cbcf23cc8c32f0cbf320c340310034f000000c003300032
noncomputable def c1190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3c30f3c3c0cf303c333003ff3ef0f8f3e00cfc0f
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1190t⟩
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tl.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tr.values = true := by
  decide +kernel
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 14398887227
noncomputable def c1191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e03f83c300c4c31000300030300f2
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1191t⟩
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  decide +kernel
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 14526887227
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c333c0303330000030000c030c0
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0cc3e30c4f3103c8f3e
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 14590887227
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c0c3c330c00003000cc033c0
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0cc3e0cc4f3103c8f3e
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 14718887227
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc313030f0c00c70c00003000cc033c0
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3030f0c0fe03c8c3e3cf8003
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 15038887227
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f8cf2f3c80f230c7c31c3c80313333ccc3030000c00300cf033031
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffff3cfccff3f3f80fec3f8cfe0fcc0ff
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 15166887227
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31cf00c0c3c330c00003000cc003c0
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0fccc3e0cc4f3103c8f3e
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 15230887227
noncomputable def c1197tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc6b0002a4d357c000052896b0002a4d017c45bdd240000000040017c000050805f0a6f74935890000528
noncomputable def c1197tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x96ae002b15000b8002c54002edea715358945bdd44c6b0dec64d358929bdd44d5f0a6f751357c45bdd44
noncomputable def c1197tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2588849936692) c1197tlll c1197tllr
noncomputable def c1197tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2edec5b865ab800a6e1c6ae0029b871ac37b16c9c6b00029b265ac37b16c9002e0029b8400037a9281be35d8b71d00000002281be3405371d25abb7b1c54c6aedec715312d014dc74c4b5d8b71d25ac000a6c9
noncomputable def c1197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3413291084884) c1197tll c1197tlr
noncomputable def c1197trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc4b40535f8b12d762dedebe35d8b7b7af8d014dede00000537b7b12d014dede0001d8b7b7a5a7b7b1ab6969e002aadb1a7800aab6000e000aa5b1abb7b16e100000114e080007525382000edea6a5b1a7b7b1ab6
noncomputable def c1197trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd5f116f63af58945bd8eb05f116f63ac17c29bd8ebbe35d8d6eff58929bd8ebd5f0a6f63aef8d0155bbf0001d4d6e7f12d0155bbf000116f520f12d762d7e2be35d8b5f8800029bd48300000156e7f12d7635bbf
noncomputable def c1197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3267666171874) c1197trl c1197trr
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2588715718369) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x45bd537adec7b16814d0014dea40010000), (unpackWindows 11 3 5 0x17c6b12d635896b1abe017c635796ae005f5890000), c1197t⟩
theorem c1197tlll_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tlll.values = true := by
  decide +kernel
theorem c1197tllr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tllr.values = true := by
  decide +kernel
theorem c1197tll_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2588849936692) c1197tlll c1197tllr (by decide +kernel) c1197tlll_closed c1197tllr_closed
theorem c1197tlr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tlr.values = true := by
  decide +kernel
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3413291084884) c1197tll c1197tlr (by decide +kernel) c1197tll_closed c1197tlr_closed
theorem c1197trl_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197trl.values = true := by
  decide +kernel
theorem c1197trr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197trr.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3267666171874) c1197trl c1197trr (by decide +kernel) c1197trl_closed c1197trr_closed
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2588715718369) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 14206887287
noncomputable def c1198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff0ff33ff00330fbc3e03fccf203cb0f200c40003033c0cc0c7cf2
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1198t⟩
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  decide +kernel
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 14590887287
noncomputable def c1199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c83313cc40310000c0c3c30c31
noncomputable def c1199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c3cf0f3033cf80fec00f0c3
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1199t⟩
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tl.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tr.values = true := by
  decide +kernel
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 14142935427
noncomputable def c1200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e03fc00d30340f200f0c3c0000c00f000031
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1200t⟩
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  decide +kernel
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 14142943427
noncomputable def c1201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30340f230f80310003c0030f000d
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1201t⟩
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  decide +kernel
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 14142983427
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df3f0031f0c7c3c0003c0030f0cfc
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffcfe03c8c3e33f80ff
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 14143015427
noncomputable def c1203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f40f230f80fc0003c0030f0031
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1203t⟩
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  decide +kernel
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 14143023427
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff00310fc4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff30f8cfe3ffbffd03c83fd33f7cfd3ff43f2
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 14143039427
noncomputable def c1205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f230f80310003c0030f0c3d
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1205t⟩
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  decide +kernel
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 14142895447
noncomputable def c1206t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc03ff003c8303e0c3f800313c0c4303c00003c0000c3f0f00d
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1206t⟩
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206t.values = true := by
  decide +kernel
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 14142903447
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf233cb031f0c7c0d33f3cfc0000c3cf0f0031
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff3f80ff30fbc3e33f8cff
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 14142911447
noncomputable def c1208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f230cbc0dc0cbc32c0c7cfc00c7c3c0000c3c33f3c31
noncomputable def c1208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffcfe03ffc3ef3c8c3e33fb0ff
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1208t⟩
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tl.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tr.values = true := by
  decide +kernel
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 14142935447
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0f230f8cfe00c7c310000c3c33f3c0d
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 14142943447
noncomputable def c1210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcc3ef0340f233fbc310034cfc0000c3c00c4c0d
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1210t⟩
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  decide +kernel
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 14142951447
noncomputable def c1211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0f230f8cfe00c7c310000c3c33f3c0d
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1211t⟩
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  decide +kernel
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 14142975447
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4031f0c4cfc0003c0030f3cfc
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffcfe03c8c3e33f80ff
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 14142983447
noncomputable def c1213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3f8c3e33f80fff0f4031f0c4cfc0000c3cf3f00f2
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1213t⟩
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  decide +kernel
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 14142991447
noncomputable def c1214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcfe30f8cfe03ffc32f0c7c3df3f000030f0cfc00c40f2
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1214t⟩
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  decide +kernel
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 14143015447
noncomputable def c1215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0f230f8cfe00c7c310000c3c33f3c3d
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1215t⟩
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  decide +kernel
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 14143023447
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f43f1f0f4cfd3ff00310000c3c33f3c31
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f8ffe03fc3f23ff7ffd03c8c3e
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 14143031447
noncomputable def c1217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0f230f8cfe00c7c310000c3c33f3c3d
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1217t⟩
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  decide +kernel
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 14143039447
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c7c31f0f4cfc0000c3cf0f3cfc
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33fbcfe03ffcff
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 14654887487
noncomputable def c1219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc0300c400030f00f2
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1219t⟩
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  decide +kernel
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 14142983547
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4c3df0f40fdf3f00310000c3c33f3c31
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0ff0ffcfff30f8cfe3ff7ffd03cbcfe
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 14398887567
noncomputable def c1221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0c0f20000c3c00c4c3e
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1221t⟩
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  decide +kernel
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 15038887567
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23ff3ffc00c4cfc0000c3cf0f3cfc
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcffe03f8cfe0ff83f3
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 15614895207
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e03f83c330c4c0d000300000c40f2
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 15678895207
noncomputable def c1224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e03f83c330c4c0d000300000c40f2
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1224t⟩
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  decide +kernel
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 15806895207
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c73c000c730000030000c030c0
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0cc3e3034f0d03c8f3e
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 15870895207
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc403130c70c00003000cc033c0
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0cc3e3034f0d03c8f3e
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 15998895207
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d00c4c313cc70c00003000cc033c0
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3030f0c0fe03c8c3e3cf8003
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 16446895207
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331cf0003130c70c00003000cc003c0
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0fccc3e3034f0d03c8f3e
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 16638895207
noncomputable def c1229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e03f83f330c4c0d000300000c40f2
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1229t⟩
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  decide +kernel
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 15486919207
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff0ff33ff00330fbc3e03fccf203cb0f2303400000c7031f037cf2
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 15806919207
noncomputable def c1231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e000f0030034c0d0000c0000c40f2
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1231t⟩
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  decide +kernel
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 16446919207
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d0cc4c0d0c34fc00000cc00f00031
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc3cc3f3cfcf33330f8f3ec0cc0f3
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 15422983207
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3f8c3e33f80fff3f7c3d33f7c31000003130f40f2
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 15486999207
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf20c0f830fd3c3f7f0fd3c0c7f03100003c000000c4303d
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffc03ff0cffcf3ff3c0fff03f3c3fbf0fe3c00c00ff
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 15423015427
noncomputable def c1235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f40f230f80fc0003c0030f0031
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1235t⟩
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  decide +kernel
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 15423015487
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfd00c7c3130f43fc3ff0cfc00000fcf3f3ffc
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fccfe03c8c3ef3f80ff
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 18046887207
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fe3c00c303e0c3f8f0fe3c0c7f03100003c000000c400f2
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffff0ff00ffc33ff003fc30ff0c0fcf03ffc0fcf0ff
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 18366887227
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc313cc4c0c3c30031cc030c000030000c033c0
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc3c3ff0cc3ff00ff0330f8f3e03fbcc3
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 18366887327
noncomputable def c1239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30fbc0330fc031000000c30300f2
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1239t⟩
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  decide +kernel
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 18366887367
noncomputable def c1240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfc0c3f00ff03f30cc3e03c803e3c300000c00c0c00c4f3e
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1240t⟩
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  decide +kernel
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 18366887387
noncomputable def c1241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff300fc0300fc0f230f8c0c000000c00c4003
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1241t⟩
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  decide +kernel
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 18366887447
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe03c8c3e33f80310000c3cf0f3c31
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 18366887527
noncomputable def c1243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c80310cc4f3c00003c030f00fc
noncomputable def c1243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cffcc33cfbc03fc0ffc3
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1243t⟩
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  decide +kernel
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 18366887567
noncomputable def c1244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf80f230f8f3c000030030f0031
noncomputable def c1244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3c3f00ff03f30ffc3
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1244t⟩
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tl.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tr.values = true := by
  decide +kernel
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 18366887587
noncomputable def c1245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc0f20000c3c00c4c3e
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1245t⟩
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  decide +kernel
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 18686895207
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fefc3f8303efc03400f20c3f8f031fc0c7f00000003c000000c4f00d
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3fffc3fc03ff0cffc00ff0c3fcf03ffc0cc303ffc0fcf0ff
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 18686943207
noncomputable def c1247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fc0f230fbc330034c0d0003c0000c7c0d
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1247t⟩
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  decide +kernel
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 18686951207
noncomputable def c1248t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0c0f8f0330c0fcf00d00003f000000c400f2
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1248t⟩
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248t.values = true := by
  decide +kernel
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 18686983207
noncomputable def c1249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0f40f230fbc310003c0000c4c3d
noncomputable def c1249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1249t⟩
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tl.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tr.values = true := by
  decide +kernel
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 18687023207
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd03c83fd33f7cfd3ff4c3df0f40310003c000fc40fd
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fcffe30f8cfef0cc0ff
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 18687031207
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fe3c0cc303e0c3f8f0fe3c0f7f03d00003f000000c400f2
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffff0ff00ffc33ff003fc30ff0c0fcf03ffc0fcf0ff
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 18687039207
noncomputable def c1252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff0ccc3f03ffc3d03c80310003c0030f4c3e
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1252t⟩
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  decide +kernel
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 18750887207
noncomputable def c1253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3ffc3333fbcfe03c800000c7c3130f8c3f
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1253t⟩
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  decide +kernel
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 19006887227
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0c40f2c3cbccc000300c3330031
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcc3f30fbc3ef0cfc3f
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 19006887267
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03f8c3e03cb03eccf8fcc00c4ccc00003c00f30331
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ff3fcfff330fccf3f3cfc330ffb3fefccc3f3
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 19006887327
noncomputable def c1256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3ff3cfc33fccfff330f803103c8ccc000030c3f30f3e
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1256t⟩
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  decide +kernel
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 19006887367
noncomputable def c1257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0cc40f230f8fcc00003c03330031
noncomputable def c1257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cffcf3f0cff3303cfff3
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1257t⟩
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  decide +kernel
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 19006887387
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf833103c8c3e0f30fcc00000c03330031
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3f0cfcf3ff3ccff30ccff3333cfff3
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 19006887527
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c80310cc43fc00003c033f0ffc
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cffcf33cfbc33fccfff3
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 19006887567
noncomputable def c1260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0cc40f230f8ffc00003c033f0031
noncomputable def c1260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3f3f0cff33f3cfff3
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1260t⟩
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  decide +kernel
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part078
