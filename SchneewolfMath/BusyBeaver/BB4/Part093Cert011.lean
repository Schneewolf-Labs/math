import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c1160M : Machine 4 := unpackMachine4 10050312677
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8f323c34ccd3f34001030403c00c03300cf0c0d
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f0c3ff0ff3cfff33fcbc33fccc00f
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 12610312677
noncomputable def c1161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff200ccc323cc8cf20304ccd00c003c0cf0fcd
noncomputable def c1161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c30f3c3ff0f003cc0ffccfcf3ffcfc0f
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1161t⟩
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tl.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tr.values = true := by
  decide +kernel
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 16450312677
noncomputable def c1162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfcccd30cbc3303070c100c003cc0f0cc1
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1162t⟩
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  decide +kernel
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 17730312677
noncomputable def c1163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffcf2f0cc33ff0cbccd30c80c100c003c3334cf2
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1163t⟩
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  decide +kernel
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 19010312677
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc8c323f37fcd3cc8ccdf33433c00c003c03043cd
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff0cfcf3ffcfcff3ffcccf30ccff33f3cfc3f
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 22850312677
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23f34c323cc80c100c003c0cf0ccd
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3ffff3f0cff33f3cfc3f
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 1093568677
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef0cf0c133f4c320ff33fc00c003cc0f00c1
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 1096768677
noncomputable def c1167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c3073fcc3f03fcc004ff000f03f000c0cf0cfc00fc
noncomputable def c1167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3bc3330c8c0e3338cfd0ff703dcf04fc1c3f73fd
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1167t⟩
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tl.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tr.values = true := by
  decide +kernel
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 1099968677
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f4fc103f43c103070c1cf043fc03f30fc3fc00300fc33f000f33fc
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfce30cc3cec338ccecf38c0e003b00ec0c83fdcff403230c80ce
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 1112768677
noncomputable def c1169tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc003f00cfc00ff0003c000c000f0033c00c3c
noncomputable def c1169tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffd0c3f43cfd0cff4033d00f04003d030f40f3d
noncomputable def c1169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1169tll c1169tlr
noncomputable def c1169trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cce0cc383f0e0c338300e0f0c833320fcc83c0e
noncomputable def c1169trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff33c3ccfcf33cfccf3330ff38f0333f0ccff33
noncomputable def c1169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1169trl c1169trr
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1169t⟩
theorem c1169tll_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tll.values = true := by
  decide +kernel
theorem c1169tlr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tlr.values = true := by
  decide +kernel
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1169tll c1169tlr (by decide +kernel) c1169tll_closed c1169tlr_closed
theorem c1169trl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169trl.values = true := by
  decide +kernel
theorem c1169trr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169trr.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1169trl c1169trr (by decide +kernel) c1169trl_closed c1169trr_closed
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 1115968677
noncomputable def c1170t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33330f338f03300c383032030c830ce0c3f400c103f04003c000c003f000ff00cfd
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c1170t⟩
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170t.values = true := by
  decide +kernel
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 1125568677
noncomputable def c1171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33f0cbcfd30c8cfe0304ffcfff3c3c00c003c0ff0cfd
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1171t⟩
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  decide +kernel
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 1128768677
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf0043fccff0ffcc0f0cfc00c303000f3cfc
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0ccc32f0f8cfef0f4cfdc304cc1f307cfd
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 1131968677
noncomputable def c1173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33f0f8c32f0c8cfe33f7ffc03043fc00c003c3ff3cfd
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1173t⟩
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  decide +kernel
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 1141568677
noncomputable def c1174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f80c100c003c0ff0cfd
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1174t⟩
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  decide +kernel
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 1144768677
noncomputable def c1175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333f8ffe30c8cfd0ff4c3e0f043fc030403c00c03f003f00fd
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1175t⟩
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  decide +kernel
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 1093576677
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c133043fccff00c1c0f00fc00c303000f30fc
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc0e3338fce0ff73fdcf04fc133f4c32
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 1096776677
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33043c1c0040c1c3070fc0ff303c00c003c03f33fc
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcef0ccc323038cce33f43fd3f0703dc3f73fd
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 1099976677
noncomputable def c1178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fdc3f4cfd3f043c1cf040fd03043fccff00fc00c003cc3f30c1
noncomputable def c1178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc33cf38cce0f38fce033b00e3038c3200cb032003b0ce
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1178t⟩
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tl.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tr.values = true := by
  decide +kernel
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 1115976677
noncomputable def c1179tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f430fd0030403c103f040cfc00ff00c3c000c0003c003f00ffc
noncomputable def c1179tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33320fcc83032030c83c3203ff43ffd0f3f403fd0cff40032
noncomputable def c1179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1179tll c1179tlr
noncomputable def c1179trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ce0ff383f0e0c3383cce00c38330e0c0380c0e0f0380f0e
noncomputable def c1179trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffccff333c3ccfcf30ccccf3333c0cc3c333f0cc3f33
noncomputable def c1179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1179trl c1179trr
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1179t⟩
theorem c1179tll_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tll.values = true := by
  decide +kernel
theorem c1179tlr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tlr.values = true := by
  decide +kernel
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1179tll c1179tlr (by decide +kernel) c1179tll_closed c1179tlr_closed
theorem c1179trl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179trl.values = true := by
  decide +kernel
theorem c1179trr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179trr.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1179trl c1179trr (by decide +kernel) c1179trl_closed c1179trr_closed
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 1125576677
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00c10f040fcf3f003c00c3c30f0f03fc
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cccfef3f8ffef0c8c3e3ff7ffd30cbc3e
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 1128776677
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3043c1c307c010304cc10ff00fcc3f003c00c3030c0f33fc
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3330fbffd30c8cfecff7cfd0ff7c3d3f07fc133f4ffd
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 1131976677
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd0ff00c100c003c03f03c1
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3f8ffefffbc3e30cbc3230f8cfe
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 1141576677
noncomputable def c1183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffef0ccc3e0ff4c3233f80c10f040fc00c003c0ff0cfd
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1183t⟩
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  decide +kernel
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 1144776677
noncomputable def c1184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3330f83fd30c8cfe03f40c10f040fc00c003c0ff0cfd
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1184t⟩
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  decide +kernel
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 1093584677
noncomputable def c1185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3bc333038cfd30c83cec3040fc030403c00c3030c0f0cc1
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1185t⟩
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  decide +kernel
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 1125584677
noncomputable def c1186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ff8c32f0f8ffe33f7cfc030403c00c3c3033f3cfd
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1186t⟩
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  decide +kernel
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 1128784677
noncomputable def c1187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c83fe030403000f0cfd
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1187t⟩
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  decide +kernel
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 1131984677
noncomputable def c1188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ff8cfef3f8ffef0cbcfd30c80c100c003c33f7c3e
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1188t⟩
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  decide +kernel
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 1141584677
noncomputable def c1189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3333f8c3230f83fe0f043fc030403c00c03f003f0cfd
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1189t⟩
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  decide +kernel
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 6210392677
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc33003c0cf33f4c3200c003c0304033
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 8770392677
noncomputable def c1191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32fff4c32f3f40c133f4ffd3cf3c3c0cf003c00c033030f3f3c
noncomputable def c1191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcffc3fff3f03fccffccfff2f0cfcf2fcc8cf23fcbcf3
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1191t⟩
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tl.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tr.values = true := by
  decide +kernel
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 12610392677
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc333cc8cf23fc8cfd3ff433c00c003c0304c32
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfff3cf0ffc3fccf003cc0ffccfcf3ffcfc0f
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 16450392677
noncomputable def c1193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff30cbc33030403000f0cfd
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1193t⟩
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  decide +kernel
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 19010392677
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcfd30c80c100c003c33f7c33
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 1160768677
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0040c1c3f03fccff0ff000f03f000c0cf0cfc00fc
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3bc3330c8c0e333b0fd0ff4fc10f073c1c0f73fd
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 2453440677
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1ccf0f3cfcf303c00c303000f033c
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f333bccef0cccf23307cc130cbcf2
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 3733440677
noncomputable def c1197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fccef0cfcf230c8cf233380c1fcf3001ccf003000f033c3cf30c1
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1197t⟩
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  decide +kernel
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 6293440677
noncomputable def c1198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0ff33bcf2333b03330cbf3c030433c00c003c3cf0cf2
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1198t⟩
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  decide +kernel
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 8853440677
noncomputable def c1199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fccef0cfcf2f0c8cf233380c13cf3f3cf0f003000f0c3c0cf0c32
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1199t⟩
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  decide +kernel
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 11413440677
noncomputable def c1200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc0e333bc330304c3200c003c0cf0cf2
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1200t⟩
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  decide +kernel
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 12693440677
noncomputable def c1201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc333338033003cc3203c833c00c003c0304cf2
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1201t⟩
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  decide +kernel
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 16533440677
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304f3cfcf3c01c0f033c00c303000f333c
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bccef0cccf23307cc130cbcf2
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 17813440677
noncomputable def c1203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f3338cf2f3cbcce30cbf3c030433c00c003c3cf3c32
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1203t⟩
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  decide +kernel
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 19093440677
noncomputable def c1204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccce33cbcf2f33bf3c030433c00c003c3cf0c32
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1204t⟩
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  decide +kernel
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 21653440677
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc3cf3f3c33f3c3c00c003c30f033c
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bccef0cfcf230cbc3233cbc0e
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 24213440677
noncomputable def c1206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33c8ccef0cc0c100c003c0cf0c32
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1206t⟩
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  decide +kernel
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 25493440677
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf20fc80c100c003c0cf0c32
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 1176648677
noncomputable def c1208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333bc330c34c3230380c10f0403c00c00f003f000d
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1208t⟩
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  decide +kernel
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 1176656677
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c8cce030403000f030d
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 1176688677
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33320fcc80f0d0c0c83c32030f000c1000c00c30000f0030d
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffccff333c3ccfcf33c0ccfc330f33833ce0ff38f333
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 1176704677
noncomputable def c1211tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf040cfc00c0400c1000f00c3c000c000f0033c000fc
noncomputable def c1211tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0383c320ccc83f32000c8303203034030d03c340c32
noncomputable def c1211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c1211tll c1211tlr
noncomputable def c1211trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc33ce0ff3830330c3380cce0cc383f0e003383cce
noncomputable def c1211trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff33c3ccfcf33cfcc3f333f0cc33333ccccff33
noncomputable def c1211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c1211trl c1211trr
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1211t⟩
theorem c1211tll_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tll.values = true := by
  decide +kernel
theorem c1211tlr_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tlr.values = true := by
  decide +kernel
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c1211tll c1211tlr (by decide +kernel) c1211tll_closed c1211tlr_closed
theorem c1211trl_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211trl.values = true := by
  decide +kernel
theorem c1211trr_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211trr.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c1211trl c1211trr (by decide +kernel) c1211trl_closed c1211trr_closed
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 1176728677
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f433df3f00c130f403cf0f0cf000c3c30f3c0cfc
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33bc33f0cbc0e3338ffdfff7cfdfcf4cfd0ff4c32
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 1176736677
noncomputable def c1213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef0cc33dccf4c3203070c100c003cc0f0cc1
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1213t⟩
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  decide +kernel
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 1176752677
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf430103043c100f00fc00c00f00fc03fc
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc33f0cccf333383ce30c8c0e0338fce
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 1176768677
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc830320f0c8033d000f40c3d03cf400c1003f00cfc000f00030003c00cf0030f003c1
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffccfcf33cfccff333f0ccf3333c3cc3fce0f33833ce0fc38300e0f038330e0c338f033
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 3743040677
noncomputable def c1216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f333bc33030403000f0c32
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1216t⟩
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  decide +kernel
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 8863040677
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff233cbcf23cc8c32f0cbf32fcf033c3cf0c3c00c003cf0f00c1
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf3c3fc0f0c3ff0ff3cfc33fcccfce333bcceff3bff3
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 16543040677
noncomputable def c1218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfcc32333bc3303070c100c003cc0f0cc1
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1218t⟩
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  decide +kernel
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 21663040677
noncomputable def c1219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfc0ff033c00c00f000f00fc
noncomputable def c1219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c38c0ef038cf20f04c323cc8ff2
noncomputable def c1219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1219tll c1219tlr
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33f30ffc3f3cffff3fccfcf3ff38ccef338fcef0cc03f
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1219t⟩
theorem c1219tll_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tll.values = true := by
  decide +kernel
theorem c1219tlr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tlr.values = true := by
  decide +kernel
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1219tll c1219tlr (by decide +kernel) c1219tll_closed c1219tlr_closed
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 1192776677
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1f3043c1c307c010304cc10ff00fcc3f003c00c3030c0f33fc
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3333f8c3230fbcfe3ff43fdcff4cfdff07c3df3f7ffd
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 1205440677
noncomputable def c1221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c8cfe0ff003000f00c1
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1221t⟩
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  decide +kernel
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 1208648677
noncomputable def c1222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3230f8cfe03040cd00c003c03f03cd
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1222t⟩
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  decide +kernel
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 1208656677
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3cd30c8cfe030400d00c003c00040cd
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 1208664677
noncomputable def c1224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef0ccc3e30c803e03f83c103340fc00c003c03043cd
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1224t⟩
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  decide +kernel
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 1208696677
noncomputable def c1225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfe3ff8c3203343cd30f80c10ff030100f003003c03f003f03c1
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1225t⟩
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  decide +kernel
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 1208704677
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf343c103343fc00c003c03f00c1
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfc3333cc3fe0cc8c3e33f8ffe
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 1208728677
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c133f4cfc00c003cf0f3cfc
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc323ff7ffd30cbc3e
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 1208736677
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f70c13307cc1c0f3c0100c303000f00c1
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330c8cfef3f8ffdf3f43fdcff7ffd
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 1208744677
noncomputable def c1229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c8cfe030403000f03fd
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1229t⟩
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  decide +kernel
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 1208768677
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3330f83fd30c8cfe0f043fc030403c00c03f003f00fd
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 1208776677
noncomputable def c1231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffef0ccc3e0ff4c3233f80c10f040fc00c003c0ff00fd
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1231t⟩
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  decide +kernel
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 15291840677
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20304c32f0cbcfc00c003cf0f3ffc
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333fcffe33fbcfe0ffbffe
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 8895040677
noncomputable def c1233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2fcc8cf2f0c80c130c8f323cf3c3c0cf003c00c033030f3f3c
noncomputable def c1233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcffc3fff3f03fccffccfffef0cfcfeffc8cfe3ffbcf3
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1233t⟩
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tl.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tr.values = true := by
  decide +kernel
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 10175040677
noncomputable def c1234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc33033ccfe30c8c3e3ff80c10ff030100f003003c03f003f03c1
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1234t⟩
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  decide +kernel
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 15295040677
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80c130c8cfc00c003cf0f3cfc
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33fbcfef0cfcff
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 21695040677
noncomputable def c1236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3ff8c3e33fbc330f043fc030403c00c03f003f0c32
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1236t⟩
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  decide +kernel
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 22975040677
noncomputable def c1237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcffe30f8cfef0cc0c10f040fc00c003c0ff0c32
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1237t⟩
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  decide +kernel
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 3778272677
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3200cf00d03343cd03070c100c003c000400d
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cf333c3cfcfccff303cf0f30fcc00f
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 3778288677
noncomputable def c1239tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc0cc3c3303ccc33030000c300300c0c00330
noncomputable def c1239tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330700c1f0307c00100cf3033cf0cf000c1
noncomputable def c1239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196668) c1239tll c1239tlr
noncomputable def c1239trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3032f03343ccdcf33400cdf3304fcc13003700cd
noncomputable def c1239trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33cf30f0c33cf033cc3c83cf2cf3c8f00f
noncomputable def c1239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1239trl c1239trr
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fcc00), c1239t⟩
theorem c1239tll_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tll.values = true := by
  decide +kernel
theorem c1239tlr_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tlr.values = true := by
  decide +kernel
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196668) c1239tll c1239tlr (by decide +kernel) c1239tll_closed c1239tlr_closed
theorem c1239trl_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239trl.values = true := by
  decide +kernel
theorem c1239trr_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239trr.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1239trl c1239trr (by decide +kernel) c1239trl_closed c1239trr_closed
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 8898240677
noncomputable def c1240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333fcf2f0c8cf2f0cc0c13cf3f3cf0f003000f0c3c0cf0c32
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1240t⟩
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  decide +kernel
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 10178256677
noncomputable def c1241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf30cbc33030403000f030d
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1241t⟩
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  decide +kernel
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 10178272677
noncomputable def c1242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0cc0f30fcc30d00c003c0304c32
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1242t⟩
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  decide +kernel
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 10178288677
noncomputable def c1243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8f0d30c8f320304c0d00c003c0cf030d
noncomputable def c1243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffcfc0ff0cff33f3cff0f
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1243t⟩
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  decide +kernel
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 10178296677
noncomputable def c1244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8f32303430d3c34001030403c00c03300cf000d
noncomputable def c1244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff33fcbc33fccfc0f
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1244t⟩
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tl.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tr.values = true := by
  decide +kernel
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 10178312677
noncomputable def c1245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc8c320c34f0d3cc8001030403c00c03300cf0c0d
noncomputable def c1245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33c3f3ffcc0f3f0cff33f3cc00f
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1245t⟩
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  decide +kernel
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 10178336677
noncomputable def c1246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33333c33dccf4c3203070c100c003cc0f0cc1
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1246t⟩
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  decide +kernel
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 10178344677
noncomputable def c1247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333fcf2f0c8cf2f0cff3d0cf4f3d30f403000f00c1f0f4c32
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1247t⟩
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  decide +kernel
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 10178384677
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf033003c80cf20ccc830320f0c83f3200cf4003d030f40c3c000c0003c003040f3d
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0c33c330f0fc3c3ccf0c03cf3f33ffccf0f33ccccff333f3cc3c0f
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 10178392677
noncomputable def c1249t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c0cf300fcc0ff300cf43032000c0003c00304f033
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c1249t⟩
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249t.values = true := by
  decide +kernel
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 11464640677
noncomputable def c1250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0c3bc33030403000f0c32
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1250t⟩
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  decide +kernel
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 11477440677
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc38cf23fc8c0e0304c3200c003c0cf0f32
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffcfc0ff0cff33f3cff0f
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 11496640677
noncomputable def c1252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33333cc320cfb33e03070c100c003cc0f0cc1
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1252t⟩
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  decide +kernel
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 11509440677
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff230f8f320f04c3233c80fc0ff003c00c00f00cf00c1
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33ff33f3ccffe3cf8cfef0cfff3
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 16578272677
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccd3307cc1f034c01030403c00c3030c0f30c1
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3fff3cf03fc0cfc3333cccff
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 21701440677
noncomputable def c1255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ff0c130c8cce0ff33fc00c003cc0f00c1
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1255t⟩
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  decide +kernel
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 21707840677
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fc133f0700c130ff000c103f04003c00ff303f0000c003f030fc303fc
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ff30ff3c0cc00ffc03fc30cecc3383032cff070032300383033
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 21717440677
noncomputable def c1257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff033c3cf0c3c00c003cf0f3f3c
noncomputable def c1257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffccef0cfc3ff3cbc0e30cbc3233c8cce
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1257t⟩
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  decide +kernel
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 21723840677
noncomputable def c1258tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133f03fc3ff033c00c03f000f00fc
noncomputable def c1258tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e0038c0ef038cf200c8c323cc8ff2
noncomputable def c1258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1258tll c1258tlr
noncomputable def c1258trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3330cfc333cccfcefc38ccef33bfce
noncomputable def c1258trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0ffffcfc3ffcfccff
noncomputable def c1258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1258trl c1258trr
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1258t⟩
theorem c1258tll_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tll.values = true := by
  decide +kernel
theorem c1258tlr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tlr.values = true := by
  decide +kernel
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1258tll c1258tlr (by decide +kernel) c1258tll_closed c1258tlr_closed
theorem c1258trl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258trl.values = true := by
  decide +kernel
theorem c1258trr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258trr.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1258trl c1258trr (by decide +kernel) c1258trl_closed c1258trr_closed
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 21727040677
noncomputable def c1259tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133f03fc3ff033c00c00f000f00fc
noncomputable def c1259tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3bc0e3c38ff230c8f3233c8c0e
noncomputable def c1259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1259tll c1259tlr
noncomputable def c1259trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3ffcfc33f338fceff3bf33
noncomputable def c1259trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c1259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1259trl c1259trr
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1259t⟩
theorem c1259tll_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tll.values = true := by
  decide +kernel
theorem c1259tlr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tlr.values = true := by
  decide +kernel
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1259tll c1259tlr (by decide +kernel) c1259tll_closed c1259tlr_closed
theorem c1259trl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259trl.values = true := by
  decide +kernel
theorem c1259trr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259trr.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1259trl c1259trr (by decide +kernel) c1259trl_closed c1259trr_closed
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 21733440677
noncomputable def c1260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3fbc3233fbc330304ffcfff3c3c00c003c0ff0c32
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1260t⟩
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  decide +kernel
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 21739840677
noncomputable def c1261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3fbc3e33fbc3330cbffc03043fc00c003c3ff3c32
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1261t⟩
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  decide +kernel
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 21743040677
noncomputable def c1262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffcfef0f8cfef0cc0c13ff3ffcf3f003000f0cfc0ff0c32
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1262t⟩
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  decide +kernel
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 21749440677
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccfef0cc0c100c003c0ff0c32
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 21755840677
noncomputable def c1264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff8ffef0ccc320fc83fc00c003c0304cfe
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1264t⟩
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  decide +kernel
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 21759040677
noncomputable def c1265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff03fccff3ff8c3e33fbc330f043fc030403c00c03f003f0c32
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1265t⟩
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  decide +kernel
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 22978256677
noncomputable def c1266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3cd30cbc33030400d00c003c00040cd
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1266t⟩
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  decide +kernel
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 22978288677
noncomputable def c1267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c83cd3f34c320cf00c100c033000f0ccd
noncomputable def c1267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffffcfc3ff0cff33f3cff3f
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1267t⟩
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tl.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tr.values = true := by
  decide +kernel
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 22978312677
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbc3330c8f3233c8ccd0f3433c00c003c0304fcd
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffff3f0ffcf3fccc0f30fcc33f
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 22978336677
noncomputable def c1269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f70c13307cc1c0f3c0100c303000f00c1
noncomputable def c1269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30cbc3333fcffdf3f43fdcff7ffd
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1269t⟩
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tl.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tr.values = true := by
  decide +kernel
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 22978352677
noncomputable def c1270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30cbc33030403000f03fd
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1270t⟩
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  decide +kernel
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 22978384677
noncomputable def c1271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcbc3333fc3fd00c003c0304c32
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1271t⟩
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  decide +kernel
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 22978392677
noncomputable def c1272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc330fcc3fd00c003c0304c32
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1272t⟩
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  decide +kernel
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 24277440677
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0f38f3233c8ff20cf00c100c033000f0c32
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffffcfc3ff0cff33f3cff3f
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 24309440677
noncomputable def c1274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccff0ff8c3e33f8ffe0f043fc030403c00c03f003f0c32
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1274t⟩
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  decide +kernel
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 76232677
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f043c1cf040c10ff33fcc3040fccfc003c33c003003c30f00fc30fc
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0f3ce33383ce3f380cec038c0e30cb3cd00cb032003b0ce
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 140232677
noncomputable def c1276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cdcf04fc1c3073fc03043c1c3f003c03f30f000c00f033c03fc
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f303cf38cce0f38fce033b00e3038c3200cb032003b0ce
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1276t⟩
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tl.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 204232677
noncomputable def c1277tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccfc0ff000f0cf000c00f0c3c03f0
noncomputable def c1277tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdcf04fc10f370c10ff33fc03043c1
noncomputable def c1277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1277tll c1277tlr
noncomputable def c1277trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ecfc800ec03b0f2c0c8c3203c83f2
noncomputable def c1277trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f3cec338cce0f38fce
noncomputable def c1277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1277trl c1277trr
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1277t⟩
theorem c1277tll_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tll.values = true := by
  decide +kernel
theorem c1277tlr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tlr.values = true := by
  decide +kernel
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1277tll c1277tlr (by decide +kernel) c1277tll_closed c1277tlr_closed
theorem c1277trl_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277trl.values = true := by
  decide +kernel
theorem c1277trr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277trr.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1277trl c1277trr (by decide +kernel) c1277trl_closed c1277trr_closed
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 396232677
noncomputable def c1278tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cccf003ccfc0ff0c0f30f033c0c3000c303003c03f0
noncomputable def c1278tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf340cdcf04fc1c3370c133073fcc3f03fc03043c1
noncomputable def c1278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1278tll c1278tlr
noncomputable def c1278trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xec03b3f233c83f23fc8f3203c8332c0c8c32cccb0f2
noncomputable def c1278trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03cf38fce0c0f0ce3338f0e0c3b30e03383ce
noncomputable def c1278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1278trl c1278trr
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1278t⟩
theorem c1278tll_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tll.values = true := by
  decide +kernel
theorem c1278tlr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tlr.values = true := by
  decide +kernel
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1278tll c1278tlr (by decide +kernel) c1278tll_closed c1278tlr_closed
theorem c1278trl_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278trl.values = true := by
  decide +kernel
theorem c1278trr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278trr.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1278trl c1278trr (by decide +kernel) c1278trl_closed c1278trr_closed
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 460232677
noncomputable def c1279tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc0cf333c00f33f03fc303c33c00f0c3c033000c3030ccc03f0
noncomputable def c1279tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0343cd3f043c1cf0400dc304c0103040010ff33fcc004cc1
noncomputable def c1279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1279tll c1279tlr
noncomputable def c1279trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0e003b00ecfc8cf20fc8ff203cb3323cc8c3200cb0320ccb0f2
noncomputable def c1279trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf03300c003c00c303cf38cce0f380cecc38f0ec338fce
noncomputable def c1279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1279trl c1279trr
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1279t⟩
theorem c1279tll_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tll.values = true := by
  decide +kernel
theorem c1279tlr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tlr.values = true := by
  decide +kernel
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1279tll c1279tlr (by decide +kernel) c1279tll_closed c1279tlr_closed
theorem c1279trl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279trl.values = true := by
  decide +kernel
theorem c1279trr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279trr.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1279trl c1279trr (by decide +kernel) c1279trl_closed c1279trr_closed
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 524232677
noncomputable def c1280tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f0ff000f033c33c03f000c00f0c3c33f0
noncomputable def c1280tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c83cdcf340320f073c1cff00c1c304fc1
noncomputable def c1280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1280tll c1280tlr
noncomputable def c1280trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e303b3f23fc800ec3c8cf2ccc8f3203c83f2
noncomputable def c1280trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f3ce3f38303c338ccecc38f0e03383ce
noncomputable def c1280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1280trl c1280trr
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1280t⟩
theorem c1280tll_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tll.values = true := by
  decide +kernel
theorem c1280tlr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tlr.values = true := by
  decide +kernel
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1280tll c1280tlr (by decide +kernel) c1280tll_closed c1280tlr_closed
theorem c1280trl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280trl.values = true := by
  decide +kernel
theorem c1280trr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280trr.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1280trl c1280trr (by decide +kernel) c1280trl_closed c1280trr_closed
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 588232677
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f34c032033f000c100f34003c030f03cf0000c030f00ffc000fc
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c0f030f0383f0e0000cc3f233fc8cf32330c83c320fcc8300e
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 716232677
noncomputable def c1282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0ccc3cdc0c8c3200f00fc00c0cf03fc00c1
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1282t⟩
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  decide +kernel
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 780232677
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c1fcf07c0fc0030433c1000f000fc000c030f0cc3c0c0fc
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33ffccc0f330fccf3f330c0c8300e30f37c3cd300cb300e
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 844232677
noncomputable def c1284tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff3cffcc03f00ffcc3ff330f0000f300f0000c000f00c3c000fc
noncomputable def c1284tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cdc0f3703c130f07c3c10030700c1cfff0fffcffff003c1
noncomputable def c1284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1284tll c1284tlr
noncomputable def c1284trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033bc0cefcfcb000e0c03833f2ccfc8c032f0f3400320c0c8f3f2
noncomputable def c1284trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33ffccfcf330fccf3f3303ccf0f33ccf38f3cefcf38cf33
noncomputable def c1284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1284trl c1284trr
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1284t⟩
theorem c1284tll_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tll.values = true := by
  decide +kernel
theorem c1284tlr_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tlr.values = true := by
  decide +kernel
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1284tll c1284tlr (by decide +kernel) c1284tll_closed c1284tlr_closed
theorem c1284trl_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284trl.values = true := by
  decide +kernel
theorem c1284trr_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284trr.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1284trl c1284trr (by decide +kernel) c1284trl_closed c1284trr_closed
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 1036232677
noncomputable def c1285tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f0ff000f033c33c03f000c00f0c3c33f0
noncomputable def c1285tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c83cdcf340320f073c1cff00c1c304fc1
noncomputable def c1285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1285tll c1285tlr
noncomputable def c1285trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e303b3f23fc800ec3c8cf2ccc8f3203c83f2
noncomputable def c1285trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf3ce3f38333c338ccecc38f0e03383ce
noncomputable def c1285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1285trl c1285trr
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1285t⟩
theorem c1285tll_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tll.values = true := by
  decide +kernel
theorem c1285tlr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tlr.values = true := by
  decide +kernel
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1285tll c1285tlr (by decide +kernel) c1285tll_closed c1285tlr_closed
theorem c1285trl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285trl.values = true := by
  decide +kernel
theorem c1285trr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285trr.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1285trl c1285trr (by decide +kernel) c1285trl_closed c1285trr_closed
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 1100232677
noncomputable def c1286tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcc3f033c00f303cccf03f0cfc30f000c00f033c0ff0
noncomputable def c1286tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3403203370cd0f343c1cf070c1cff00c13304fc1
noncomputable def c1286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1286tll c1286tlr
noncomputable def c1286trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00e0fcb3f23fc80f2c3cb33230c83323cc8cf2
noncomputable def c1286trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccccf33cf38fce0ccf0ce3338f0e0c3b30e03383ce
noncomputable def c1286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1286trl c1286trr
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1286t⟩
theorem c1286tll_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tll.values = true := by
  decide +kernel
theorem c1286tlr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tlr.values = true := by
  decide +kernel
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1286tll c1286tlr (by decide +kernel) c1286tll_closed c1286tlr_closed
theorem c1286trl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286trl.values = true := by
  decide +kernel
theorem c1286trr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286trr.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1286trl c1286trr (by decide +kernel) c1286trl_closed c1286trr_closed
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 1164232677
noncomputable def c1287tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f0ff000f033c33c03f000c00f0c3c33f0
noncomputable def c1287tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c83cdcf340320f073c1cff00c1c304fc1
noncomputable def c1287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1287tll c1287tlr
noncomputable def c1287trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e303b3f23fc800ec3c8cf2ccc8f3203c83f2
noncomputable def c1287trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf3ce3f38333c338ccecc38f0e03383ce
noncomputable def c1287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1287trl c1287trr
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1287t⟩
theorem c1287tll_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tll.values = true := by
  decide +kernel
theorem c1287tlr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tlr.values = true := by
  decide +kernel
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1287tll c1287tlr (by decide +kernel) c1287tll_closed c1287tlr_closed
theorem c1287trl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287trl.values = true := by
  decide +kernel
theorem c1287trr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287trr.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1287trl c1287trr (by decide +kernel) c1287trl_closed c1287trr_closed
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 1228232677
noncomputable def c1288t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc0f330c0c8300e033cc00c100f34003c000c030f0003f0c032
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1288t⟩
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288t.values = true := by
  decide +kernel
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 76312677
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fdcf04fc1c3073fc03043c1c3f003c03f30f000c00f033c03fc
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3cf38cce0f38fce033b00e3038c3200cb032003b0ce
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 140312677
noncomputable def c1290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0f0c3fdc0c8c3203f00c100c0cf000f00fd
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1290t⟩
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  decide +kernel
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 204312677
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fdcf04fc1c3073fc03043c1c3f003c03f30f000c00f033c03fc
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3cf38cce0f38fce033b00e3038c3200cb032003b0ce
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 396312677
noncomputable def c1292tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303c0cf0ff00fc33f000f00f0c3c333000c03303cc0cf0
noncomputable def c1292tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd0ff4fc10f073c103f40c1c3043fc03f30fccff0cc1
noncomputable def c1292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c1292tll c1292tlr
noncomputable def c1292trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff200383f2c3c8cf2cfcb3323cc8c3200cb0320cc80f2
noncomputable def c1292trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0cfce0f3b3ce0f0c0cec33b30e303830e3c38cce
noncomputable def c1292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1292trl c1292trr
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1292t⟩
theorem c1292tll_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tll.values = true := by
  decide +kernel
theorem c1292tlr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tlr.values = true := by
  decide +kernel
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c1292tll c1292tlr (by decide +kernel) c1292tll_closed c1292tlr_closed
theorem c1292trl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292trl.values = true := by
  decide +kernel
theorem c1292trr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292trr.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1292trl c1292trr (by decide +kernel) c1292trl_closed c1292trr_closed
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 460312677
noncomputable def c1293tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fccff00fc00f033cc3f03f0cfc30f000c00f033c0ff0
noncomputable def c1293tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c83fd0cf733dcff43c1cf040c1cc04f01c304fc1
noncomputable def c1293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1293tll c1293tlr
noncomputable def c1293trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e0c3800ecfc8ff2c03b0f233c8f320ccb33203c83f2
noncomputable def c1293trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0c3cecf3b0ce3c380ce3338fce
noncomputable def c1293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1293trl c1293trr
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1293t⟩
theorem c1293tll_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tll.values = true := by
  decide +kernel
theorem c1293tlr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tlr.values = true := by
  decide +kernel
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1293tll c1293tlr (by decide +kernel) c1293tll_closed c1293tlr_closed
theorem c1293trl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293trl.values = true := by
  decide +kernel
theorem c1293trr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293trr.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1293trl c1293trr (by decide +kernel) c1293trl_closed c1293trr_closed
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 524312677
noncomputable def c1294tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f0ff000f033c33c03f000c00f0c3c33f0
noncomputable def c1294tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c83fdcff40320f073c1cff00c1c304fc1
noncomputable def c1294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1294tll c1294tlr
noncomputable def c1294trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e303b3f23fc800ec3c8cf2ccc8f3203c83f2
noncomputable def c1294trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f3ce3f383c3c338ccecc38f0e03383ce
noncomputable def c1294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1294trl c1294trr
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1294t⟩
theorem c1294tll_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tll.values = true := by
  decide +kernel
theorem c1294tlr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tlr.values = true := by
  decide +kernel
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1294tll c1294tlr (by decide +kernel) c1294tll_closed c1294tlr_closed
theorem c1294trl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294trl.values = true := by
  decide +kernel
theorem c1294trr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294trr.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1294trl c1294trr (by decide +kernel) c1294trl_closed c1294trr_closed
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 588312677
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0320c0c803fd033f000c103ff4003c030f03cf0000c030f00ffc000fc
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c0fc30fc3800030300ccff20c0383f320f0c8cf3230fc83c0e
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 716312677
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf07f3c10cff3f3fc00304003c003f030f0000c3c0f0cc3c3c0fc
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff33c33bf0ce03fcfc00e0c038c032f0ff700320c0cb300e
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 844312677
noncomputable def c1297tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1000f000fcc03f030f0000c000f0c03c330f0
noncomputable def c1297tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ff703fd30ff7c3c100f0703c130f0403fd
noncomputable def c1297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c1297tll c1297tlr
noncomputable def c1297trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cef033833ceccf38300e300c83032c0038c0ce
noncomputable def c1297trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c1297trl c1297trr
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1297t⟩
theorem c1297tll_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tll.values = true := by
  decide +kernel
theorem c1297tlr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tlr.values = true := by
  decide +kernel
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c1297tll c1297tlr (by decide +kernel) c1297tll_closed c1297tlr_closed
theorem c1297trl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297trl.values = true := by
  decide +kernel
theorem c1297trr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297trr.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c1297trl c1297trr (by decide +kernel) c1297trl_closed c1297trr_closed
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 1036312677
noncomputable def c1298tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f03fc0cf000c00f0c3c03f0
noncomputable def c1298tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c1c3f03fccff30c1
noncomputable def c1298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1298tll c1298tlr
noncomputable def c1298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf3ce33383ce3f380cec038c0e30cb3fd00cb032003b0ce
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1298t⟩
theorem c1298tll_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tll.values = true := by
  decide +kernel
theorem c1298tlr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tlr.values = true := by
  decide +kernel
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1298tll c1298tlr (by decide +kernel) c1298tll_closed c1298tlr_closed
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tr.values = true := by
  decide +kernel
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 1100312677
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fdcf04fc1c3073fc03043c1c3f003c03f30f000c00f033c03fc
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cf38cce0f38fce033b00e3038c3200cb032003b0ce
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 1164312677
noncomputable def c1300tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccfc0ff000f0cf000c00f0c3c03f0
noncomputable def c1300tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff73c13f070c10ff33fc03043c1
noncomputable def c1300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1300tll c1300tlr
noncomputable def c1300trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e3fc800ec0383f200cb03230cb3f2
noncomputable def c1300trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf3cec338cce0f38fce
noncomputable def c1300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1300trl c1300trr
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1300t⟩
theorem c1300tll_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tll.values = true := by
  decide +kernel
theorem c1300tlr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tlr.values = true := by
  decide +kernel
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1300tll c1300tlr (by decide +kernel) c1300tll_closed c1300tlr_closed
theorem c1300trl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300trl.values = true := by
  decide +kernel
theorem c1300trr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300trr.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1300trl c1300trr (by decide +kernel) c1300trl_closed c1300trr_closed
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 1228312677
noncomputable def c1301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf03230c8c0e03f00c100c0cf000f03fd
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1301t⟩
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  decide +kernel
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 207360677
noncomputable def c1302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300330c8c0e3f043c1cf0403203040fcc3f30f000c00f000f30c1
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1302t⟩
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  decide +kernel
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 399416677
noncomputable def c1303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0030f040cd30c80fc0c040f000c0c3000f00c1
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1303t⟩
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  decide +kernel
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 399424677
noncomputable def c1304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c1003f00cfc003040cf0000c030300ccc0003c
noncomputable def c1304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3330cc0033030c300e03334303200cc8330e
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c1304t⟩
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tl.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tr.values = true := by
  decide +kernel
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 399432677
noncomputable def c1305tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3340ccd003f00cfc003043330000f00c30000c030300f0c00c3c
noncomputable def c1305tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c33330ccc0300c0cc3030f038330e0f0c833320c038c003
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c1305t⟩
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tl.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tr.values = true := by
  decide +kernel
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 399496677
noncomputable def c1306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c0fd30c8c0e03f00c100c0c3000f03c1
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1306t⟩
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  decide +kernel
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 527360677
noncomputable def c1307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300330c8c0e03f003000f00c1
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1307t⟩
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  decide +kernel
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 4431360677
noncomputable def c1308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c00f30c8c0ec00c0c10f0403c00c00f003f0032
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1308t⟩
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  decide +kernel
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 8271360677
noncomputable def c1309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0c100c003c03f0c32
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1309t⟩
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  decide +kernel
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 9551360677
noncomputable def c1310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0ec00cc0300040c100c003c03f0c32
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1310t⟩
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  decide +kernel
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 10831360677
noncomputable def c1311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c00f30c8c0ec00c0c10f0403c00c00f003f0032
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  decide +kernel
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093
