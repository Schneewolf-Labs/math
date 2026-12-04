import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c1172M : Machine 4 := unpackMachine4 15887365397
noncomputable def c1172tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x838ca05b2a8000ca16caa001e190aaaa2ef8640000000ca05b2e81178342aba0d5e0d000001178140000000060000041071802aba045e0d1b2e8357834
noncomputable def c1172tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c10750e975a000247a55c800038200017820e08002800050e6cba045db04aae83576c16cba001db04aaea2ef6c12aba045db05b2e83576c1
noncomputable def c1172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732999650465) c1172tll c1172tlr
noncomputable def c1172trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25d6801a95e0154000100d5d6800895e975a00225795d6801a95e975a0022f295d6801abca575a045e4f955c81177c2575a0022f2a5d6801abca
noncomputable def c1172trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x556af0ef7eb65abc3bdfad90000d6b01548bc3bdfad922f0ef7eb6403c3b5c0555df0ed700008bc100c0555e08a9feb64000348fad90008adf
noncomputable def c1172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4043980145667) c1172trl c1172trr
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671124394) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xd0357022e8bc1177de080011041c0038000), (unpackWindows 10 3 5 0x1b2e955d6caa5557ad94bad575a02a80028000), c1172t⟩
theorem c1172tll_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tll.values = true := by
  decide +kernel
theorem c1172tlr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tlr.values = true := by
  decide +kernel
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732999650465) c1172tll c1172tlr (by decide +kernel) c1172tll_closed c1172tlr_closed
theorem c1172trl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172trl.values = true := by
  decide +kernel
theorem c1172trr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172trr.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4043980145667) c1172trl c1172trr (by decide +kernel) c1172trl_closed c1172trr_closed
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671124394) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 17167365397
noncomputable def c1173tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f130f30cfcc003c4c0cc000c000f000330cccc
noncomputable def c1173tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cb3f32cc3cb3c32cc0c80c320f0cb3332
noncomputable def c1173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1173tll c1173tlr
noncomputable def c1173trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030f338c0033300c3c0ecffc8300e0303830ce
noncomputable def c1173trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cfccc3f30cfc3f030cc0c0f0333c0cc03f
noncomputable def c1173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49923) c1173trl c1173trr
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1173t⟩
theorem c1173tll_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tll.values = true := by
  decide +kernel
theorem c1173tlr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tlr.values = true := by
  decide +kernel
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1173tll c1173tlr (by decide +kernel) c1173tll_closed c1173tlr_closed
theorem c1173trl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trl.values = true := by
  decide +kernel
theorem c1173trr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trr.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49923) c1173trl c1173trr (by decide +kernel) c1173trl_closed c1173trr_closed
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 22287365397
noncomputable def c1174tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c400f10c3c40cf10c3300ccc000c000f0003303ccc
noncomputable def c1174tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00e0ccc8f3320c0383c320c0c8f032030c8fc32
noncomputable def c1174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1174tll c1174tlr
noncomputable def c1174trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc0033300fcc030c3383cce3f038330e3cc38c003
noncomputable def c1174trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f300fccc3f00cfcccc3f0c0cc0c3f030fccc3
noncomputable def c1174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49923) c1174trl c1174trr
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1174t⟩
theorem c1174tll_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tll.values = true := by
  decide +kernel
theorem c1174tlr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tlr.values = true := by
  decide +kernel
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1174tll c1174tlr (by decide +kernel) c1174tll_closed c1174tlr_closed
theorem c1174trl_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174trl.values = true := by
  decide +kernel
theorem c1174trr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174trr.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49923) c1174trl c1174trr (by decide +kernel) c1174trl_closed c1174trr_closed
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 23567365397
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc8c0e30c8f3233c80f10fc40cc00c00f00f30032
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff3c3c0ff33f0c0f3033338fcec00f0c3
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 24847365397
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038c320cc8f3203c43f100c00f00330032
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff0c3330f03f0c0f3033c38ccec00c0c3
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 527373437
noncomputable def c1177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc32303b0cdc3c40cd33370fc30f00fc00f003030c3c30c0f00f1
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1177t⟩
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  decide +kernel
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 527381437
noncomputable def c1178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec00cccdc3c700d30cb0fc00c4c3c00c3c3003f00f1
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1178t⟩
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  decide +kernel
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 527413437
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf00fcffc0c3c0cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3cf0cf0ec00f30330c8f3233343cd3f34c0e
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 527421437
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c03f0031f3c3ff000c3c30fcc0c3c
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f003cc0f0c33cc8c0e3334fcd30c8f0e
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 527453437
noncomputable def c1181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b00330c8cfdf3f7c32f3f00fc33f0c3c00c3c30f0f00f1
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1181t⟩
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  decide +kernel
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 527461437
noncomputable def c1182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fc32303bcfdf0f4cfd30cbc3133f3cfcf0f0030f0c0c3c03f00f1
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1182t⟩
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  decide +kernel
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 527469437
noncomputable def c1183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003303bc0e30c8cfdf3f7c32f3f00fc33f0c3c00c3c30f0f00f1
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1183t⟩
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  decide +kernel
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 527493437
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c00c3c3030f00fc
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc32303bcfdfff00f133f4c32
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 527373457
noncomputable def c1185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003303bc0e30c8c0df037c3233c7cfc03c40fc00c303033f3cf1
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1185t⟩
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  decide +kernel
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 527381457
noncomputable def c1186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc0d30c8c0ec0c40f100c00fcc3f30f1
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1186t⟩
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  decide +kernel
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 527397457
noncomputable def c1187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300330c8c0e03c403003f0c0d
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1187t⟩
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  decide +kernel
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 527413457
noncomputable def c1188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fc32303bc0d03c4c0d30c8c3133f3cfcf0f003000f0c3c03f3c31
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1188t⟩
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  decide +kernel
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 527421457
noncomputable def c1189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033034c3230380f100c00fc00c400d
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1189t⟩
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  decide +kernel
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 527453457
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fc32303bcfdf0f4cfd30c80f1f3f3c3103f0030f0c3c3c33f0c3d
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 527461457
noncomputable def c1191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b003f0f4c32f0cbc3103c4cfc00c00fcf3f0c3d
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1191t⟩
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  decide +kernel
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 527469457
noncomputable def c1192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00fc3d30cbc32f3f00f100c00fc33f0c3d
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1192t⟩
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  decide +kernel
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 527477457
noncomputable def c1193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc0ec00cc3d00c00fc03c4c32
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1193t⟩
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  decide +kernel
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 527493457
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300330c8c0e03c403003f0c3d
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 527365477
noncomputable def c1195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303b00303c403003f0c32
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1195t⟩
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  decide +kernel
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 1807365497
noncomputable def c1196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc00cc0f3038c32f0cbc0e33c7cfc03c40fc00c303033f3cf1
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1196t⟩
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  decide +kernel
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 3087365497
noncomputable def c1197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc32303b003c0c40f100c00fcc3f30f1
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1197t⟩
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  decide +kernel
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 5647365497
noncomputable def c1198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f303b00303c403003f0c32
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1198t⟩
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  decide +kernel
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 10767365497
noncomputable def c1199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03cc0f000cc0e333b00330c83f100c80fc00c00f003c400e
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1199t⟩
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  decide +kernel
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 12047365497
noncomputable def c1200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c00fc03f0033338003300c00e00c8c3203c403003c00fc0fc4c0e
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1200t⟩
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  decide +kernel
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 15887365497
noncomputable def c1201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff0c8c0ec00fc3103c4cfc00c00fcf3f0c32
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1201t⟩
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  decide +kernel
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 17167365497
noncomputable def c1202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc32303b003f3f00f100c00fc33f0c32
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1202t⟩
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  decide +kernel
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 18447365497
noncomputable def c1203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff003f00cc3200c00fc03c4c0e
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1203t⟩
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  decide +kernel
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 21007365497
noncomputable def c1204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f303b00303c403003f0c32
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1204t⟩
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  decide +kernel
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 23567365497
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e03383f203c8cf23fc80f10fc40fc00c03f00ff0c32
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcffcfffc3fccff0fff03f30ff0030f38fce00fc0ff
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 24847365497
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3b0033c38c0e0c38cce0cc83f130c80fc00c00f003c4f32
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffcf3f30ff33f03ff3c33f0ccc3030f0c30f0f03f
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 4367365537
noncomputable def c1207tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad540067b22b550007ec82d540067b200550357eb00000000060000022ef1800000045de50b550007ec8
noncomputable def c1207tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad6a0cf6aa405a833daa92d6a0cf6aa6b5a80fdaa90001778ca0405a80fdaa92d6a03f6aa4002eafdaa9
noncomputable def c1207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1207tll c1207tlr
noncomputable def c1207trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad6a001d5daaa90000cea2d6a001d5d8aa6001abc2000a0001438002a2ef50e000a0022ea8aa6000885e
noncomputable def c1207trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad54000259c055011763f2d54006a57eb55000091f2d6a00655dab5a80195760154000100d4c80000d23
noncomputable def c1207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24296912246) c1207trl c1207trr
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931583615874) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3400641ab811745de00200038000), (unpackWindows 9 3 5 0x56b52d6a02d4aa656aa2d5402a80028000), c1207t⟩
theorem c1207tll_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tll.values = true := by
  decide +kernel
theorem c1207tlr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tlr.values = true := by
  decide +kernel
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1207tll c1207tlr (by decide +kernel) c1207tll_closed c1207tlr_closed
theorem c1207trl_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207trl.values = true := by
  decide +kernel
theorem c1207trr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207trr.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24296912246) c1207trl c1207trr (by decide +kernel) c1207trl_closed c1207trr_closed
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931583615874) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 9487365537
noncomputable def c1208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4c313cc40f133f03fc00c03f003f0ffc
noncomputable def c1208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f003c03f0cf3038ccef0cbcf2ffc8fce
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1208t⟩
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tl.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tr.values = true := by
  decide +kernel
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 10767365537
noncomputable def c1209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e30c8f3230380f100c03f003f03f1
noncomputable def c1209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33f0c33f3b003cc0f3c3
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1209t⟩
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tl.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tr.values = true := by
  decide +kernel
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 12047365537
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e333800e30c8f3230380f10fc43f000c00f003f0032
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcf0f00fcc3f3033c0cc03000f0030c0f0c3
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 22287365537
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f13fc4cf1fff00f1f3c7cfc0ff00fc00c03f033f0ffc
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffff3b003c0fcccef338c0e30cbc32f038fce
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 23567365537
noncomputable def c1212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcfce3038ccec00ccf20fc4c320ff00300fc00fc03c4ff2
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1212t⟩
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  decide +kernel
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 24847365537
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e3338c0e0cc8f320c380f10fc43f000c00f003f0c32
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3f0f03fccfccc30f0c0c3c00f303c30f3c3
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 1807365557
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f1ccfc4c0f1f03c403f1303f3c0fc000c30030003f000f1
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003cf0cefc338c0030c03b300efcfc43032cc0c830ce
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 3087365557
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f10cfc703f1c03c403f130fc7c0fcc00c700fc000c000fc303f000f1
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003fc00f3c33bf0ce3000c300e0c33830323cfc7f3f1cc0cb30ce
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 4367365557
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f100fc433f13cfc400fc000c0c0f0f03c000f1
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003cc0033003cf0ce0c0c8300e0c33bf0ce
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 10767365557
noncomputable def c1217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3038ccec00c3f100c00fc03c4c32
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1217t⟩
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  decide +kernel
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 12047365557
noncomputable def c1218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300f00f000cc0e333b00330c83f100c80fc00c00f003c400e
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1218t⟩
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  decide +kernel
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 17167365557
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f100fc433f13cfc7c0fc000c000fc303f000f1
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fcc003300fcf0cecc0c8300e0c33bf0ce
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 23567365557
noncomputable def c1220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff3f38c0e333b00333c83f130c83fc00c00fc03c4ff2
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1220t⟩
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  decide +kernel
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 24847365557
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e30c83323cc80f100c00f003f03f1
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fc30ccc3c0ff3033c38ccec00c0c3
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 4367365577
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaa802f99b19aa00000e0a13980f99a90000f38ca0550980f99a99ce603e66a67350007cc05418005f30000001157940000000060000055e718084d4001f3000000003281
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1506000885784d4000217e735000081f5426005d598055000040301548abe07caa8011563e84e6001d59a0c80000ba2000a0001438002d5e750e000a0022aaa7398007566
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36369282) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x5c08aa2af0011579c0038000), (unpackWindows 10 3 5 0x2739c273542655415064e6a84d402a80028000), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36369282) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 9487365577
noncomputable def c1223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8cf20fc4f3103c4c3230c43fc3ff00fc00c03f033f0331
noncomputable def c1223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cfc00f00fc33ccce0f3bff20fc8ff23038fce
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1223t⟩
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  decide +kernel
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 10767365577
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c38f320fc8c0e03c43f100c03f003f0c32
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33f0c33f3b003cc0f3c3
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 12047365577
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c383f230c8f3200380f10fc43f000c00f003f0032
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00fc30f3c3cc3c303cc0f0033f38003300cf03
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 17167365577
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc80ff200fc83032cc0c833f2003c40ffc33ff000fc000c00ff0303f00ff1
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc03fcff38c003303fc33ceccf3b300ecffc8300ecc3383fce
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 22287365577
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8ff1f3c43f1ffc7cfc03c40fc00c03f033f0cf1
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc00f03fc3fc3ce3f38cce303bc0ef33bfce
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 23567365577
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83f130c83fc00c03f003f00f1
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcfce3fc8c0e333b003
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 24847365577
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e3c383f20cc8f3230380f10fc43f000c00f003f0c32
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03fcf0cfc3ccff0c3330f3033f3b003030c3c3
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 1807365597
noncomputable def c1230tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1f28c8138135c14a5205cf6c81f28c0002135c7ca3084e04d7000000085cf140000000000c0000003c81c30000000f7170c0052942173db20
noncomputable def c1230tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x53c81ca0e0052973db7d4400005cf20702000140000283800002070c50114a5205cf6dc0014a4e05cf7c000000003140400007170c501
noncomputable def c1230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90796169878384) c1230tll c1230tlr
noncomputable def c1230trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x2173c80314a7c85cf29b8529f8173ca6e005280000200c529f8138172a0000173d8405800050002172a14a7c84e05ca800005cf71742
noncomputable def c1230trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x4205cf718c014a5cf7145f0004085cf718ca7ca0085cc3f0001605cf60aca7ca0084e03329f29381380cca7ca4e05cc3f
noncomputable def c1230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1418898576415) c1230trl c1230trr
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22511208974) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x8138084e05cf7138173dc5c02174e04c02138173c85cf5cf2000083c81c0000), (unpackWindows 5 3 6 0x529f29f28014a000140000), c1230t⟩
theorem c1230tll_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tll.values = true := by
  decide +kernel
theorem c1230tlr_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tlr.values = true := by
  decide +kernel
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90796169878384) c1230tll c1230tlr (by decide +kernel) c1230tll_closed c1230tlr_closed
theorem c1230trl_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230trl.values = true := by
  decide +kernel
theorem c1230trr_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230trr.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1418898576415) c1230trl c1230trr (by decide +kernel) c1230trl_closed c1230trr_closed
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22511208974) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 3087365597
noncomputable def c1231tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000838ca04aa83ed37d4ab20fb4df52ac800002810000044de500003ed3794000000006000003d07180ab20001de52ac800077d4
noncomputable def c1231tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaf41d43990a8000382000137a0e08002800050eab2089beb66ac85a6fad92aa089bea84aa85a6faa1ab2003beb659028000382
noncomputable def c1231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2939905116833) c1231tll c1231tlr
noncomputable def c1231trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x642afb4d8f950a811363e642a044d8f950abed363e542b37da6c990acdf69b2000b37da6a950a9df69b2642a77da6c990a800763e
noncomputable def c1231trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x855937da13e1565a6fb438558002213e1561df684f015537a207e15600efb43000089bd00c0005a6f4038558000207c0555a6fb43
noncomputable def c1231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014787) c1231trl c1231trr
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671123882) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9bec77d9f698113b4de89bc077cde80010f41c0038000), (unpackWindows 8 3 5 0x642aa856ac81550855802a80028000), c1231t⟩
theorem c1231tll_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tll.values = true := by
  decide +kernel
theorem c1231tlr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tlr.values = true := by
  decide +kernel
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2939905116833) c1231tll c1231tlr (by decide +kernel) c1231tll_closed c1231tlr_closed
theorem c1231trl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231trl.values = true := by
  decide +kernel
theorem c1231trr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231trr.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014787) c1231trl c1231trr (by decide +kernel) c1231trl_closed c1231trr_closed
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671123882) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 4367365597
noncomputable def c1232tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32819cd4001f3015060017cc0015557df300b350007cc0000000006000003d0718000000455e521350007cc0
noncomputable def c1232tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9aa00000e08002bef99a99aa00be66c613980f99a9016603e66a550980f99a92ce603e66a673980f99a9
noncomputable def c1232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34484865) c1232tll c1232tlr
noncomputable def c1232trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x273980075669aa004558f8b39800756684e6001d598aa822afba2000a0001438002bd0750e83200002e880028008aaa
noncomputable def c1232trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2cd48abe17d506000885784d4000217e735000081f016757dd598055000040300008abd00c05555e881f
noncomputable def c1232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1445659243878) c1232trl c1232trr
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90080130) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x55f7002e0455157d5e80010f41c0038000), (unpackWindows 13 3 5 0x4e7384e659cd50980b39aa0a832735426a2cd402a80028000), c1232t⟩
theorem c1232tll_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232tll.values = true := by
  decide +kernel
theorem c1232tlr_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232tlr.values = true := by
  decide +kernel
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34484865) c1232tll c1232tlr (by decide +kernel) c1232tll_closed c1232tlr_closed
theorem c1232trl_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232trl.values = true := by
  decide +kernel
theorem c1232trr_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232trr.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1445659243878) c1232trl c1232trr (by decide +kernel) c1232trl_closed c1232trr_closed
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90080130) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 9487365597
noncomputable def c1233tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4ffc30c4cfc00c00f003f03fc
noncomputable def c1233tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8f32fccbc3203c43f130c8332
noncomputable def c1233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1233tll c1233tlr
noncomputable def c1233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f00f0f0f3c3cc3f3033f3b0033c38ff2ffc8c0e333b0c3
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1233t⟩
theorem c1233tll_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tll.values = true := by
  decide +kernel
theorem c1233tlr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tlr.values = true := by
  decide +kernel
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1233tll c1233tlr (by decide +kernel) c1233tll_closed c1233tlr_closed
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tr.values = true := by
  decide +kernel
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 10767365597
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c383323cc8c0e03c43f100c00f003f0c32
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfc30c3c33f3b003cc0f3c3
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 12047365597
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e333800e0cc8f3230383f100c80fc00c00f003c4c32
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f0f0f3c3cc3f3033c0cc03000f0030c0f0c3
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 17167365597
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf32ccfc803f10c0cb3032303f0cffc000c00cf0003f000f1
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f33cfc33c303f0c3fc30f338c0030c0380f0e0c33803c3
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 23567365597
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc8c0e0cc8f3233c80f10fc40fc00c00f00ff0c32
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff3c3c0ff33fcc0f0c33338fcec00c3c3
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 24847365597
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38cce3cc8c0e0c383f130c80fc00c00f003c4332
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3f0f03fccfccc30f0c0c3c00f303c30f3c3
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 527533597
noncomputable def c1239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c3c00cc0e3c3b3030cc80cd30c833c00c003c03c4f32
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1239t⟩
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  decide +kernel
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 527573217
noncomputable def c1240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cc0e3c3b0030334c3200c033003c4f32
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1240t⟩
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  decide +kernel
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 527589217
noncomputable def c1241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cc0e3c3b00330c833200c00f10334f32
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1241t⟩
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  decide +kernel
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 527597217
noncomputable def c1242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f0c33c3b0030c0cc323cc80cd00c00f100c8c0e
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1242t⟩
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  decide +kernel
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 3087653217
noncomputable def c1243tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32819cd400472e00550111cb89a9c0000a0673500edcb80000000060000022ad1802cd403b72e0b350011cb8
noncomputable def c1243tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb3982399a92ce676e66a67399db99a9016608e66a66a70000ba19a9c001da5400001156959a9c00022740599db99a9
noncomputable def c1243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89797249) c1243tll c1243tlr
noncomputable def c1243trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb3980ed566000a0001438002a2ad50e000a0022aa94e28000382000a88e66a4aa700088d59a9c001db754eb8000382
noncomputable def c1243trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2cd40021d1c05501157379cd40001d1c05500004032ce6004559a73980115660166044559a7350007737
noncomputable def c1243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695495603558) c1243trl c1243trr
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695496964521) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x22a0444008a2ad01da00200038000), (unpackWindows 9 3 5 0x4e732ce602ce6a74e6a2cd402a80028000), c1243t⟩
theorem c1243tll_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tll.values = true := by
  decide +kernel
theorem c1243tlr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tlr.values = true := by
  decide +kernel
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89797249) c1243tll c1243tlr (by decide +kernel) c1243tll_closed c1243tlr_closed
theorem c1243trl_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243trl.values = true := by
  decide +kernel
theorem c1243trr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243trr.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695495603558) c1243trl c1243trr (by decide +kernel) c1243trl_closed c1243trr_closed
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695496964521) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 4367653217
noncomputable def c1244tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e8bae2b8a0000b49ae282e862e2b8a02a2eb8ae28188bae2b8a0000ab8ae280a862e2b8a0000000006000002e2b180000069ac6018862e2b8a0
noncomputable def c1244tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4d715950000034d65400045632810001358ca040004571595622f49ae282e8bd26b8a0621949ae282e86526b8a02a2f49ae2800000003281
noncomputable def c1244tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723251542176) c1244tlll c1244tllr
noncomputable def c1244tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10c445715dd45d115c57750c40293bb145d00a4eec405445715dd431135c6ec51744d71bb1431115c6ec51744571bb1015135c6ec40540293bb1
noncomputable def c1244tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x280069a22a1800526e8002ae2b40e000a69ad038002d26b40e43100a4d77517402935dd431135c57751744d715dd01500a4d774002800040e
noncomputable def c1244tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22629783005) c1244tlrl c1244tlrr
noncomputable def c1244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22621395889) c1244tll c1244tlr
noncomputable def c1244trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e8bae2b4462a1869ad11ae862e2b4462a2eb8ad11988bae2b446ba2e00526e8a862e2b446ba1800526e8a8b80149ba622e00526e98862e2b446
noncomputable def c1244trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e8bd26b4462a180019d3ae86526b4462a2f49ad11988bd26b446ba2e69ad118a86526b446ba1869ad118a8b9a6b446622e69ad119886526b446
noncomputable def c1244trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1685265495110) c1244trll c1244trlr
noncomputable def c1244trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x54457162f431115c58bee8b801474e01500000c0d0c70000a1bba180051d38a8b801474eba180019d38a86001474e62180051d3988b801474e
noncomputable def c1244trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10c70000a5345dc000294c054029362f43100a4d8bd174029362f0150034d8bd0c400d362f015135c58bd0c44d7162f45d135c58bd17400d362f
noncomputable def c1244trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1199442433583) c1244trrl c1244trrr
noncomputable def c1244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1685237819214) c1244trl c1244trr
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1685237877178) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xa029301a735c62b8d26b34d6b8ac0030000), (unpackWindows 11 3 5 0x1745d88b9517ba18c430a8622e8431002a00028000), c1244t⟩
theorem c1244tlll_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tlll.values = true := by
  decide +kernel
theorem c1244tllr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tllr.values = true := by
  decide +kernel
theorem c1244tll_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723251542176) c1244tlll c1244tllr (by decide +kernel) c1244tlll_closed c1244tllr_closed
theorem c1244tlrl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tlrl.values = true := by
  decide +kernel
theorem c1244tlrr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tlrr.values = true := by
  decide +kernel
theorem c1244tlr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22629783005) c1244tlrl c1244tlrr (by decide +kernel) c1244tlrl_closed c1244tlrr_closed
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22621395889) c1244tll c1244tlr (by decide +kernel) c1244tll_closed c1244tlr_closed
theorem c1244trll_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trll.values = true := by
  decide +kernel
theorem c1244trlr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trlr.values = true := by
  decide +kernel
theorem c1244trl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1685265495110) c1244trll c1244trlr (by decide +kernel) c1244trll_closed c1244trlr_closed
theorem c1244trrl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trrl.values = true := by
  decide +kernel
theorem c1244trrr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trrr.values = true := by
  decide +kernel
theorem c1244trr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1199442433583) c1244trrl c1244trrr (by decide +kernel) c1244trrl_closed c1244trrr_closed
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1685237819214) c1244trl c1244trr (by decide +kernel) c1244trl_closed c1244trr_closed
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1685237877178) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 5647653217
noncomputable def c1245tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xea1cdab76a1ca736adda872bb8bb6a80a8ee2edaa0ea3b8bb6a80a8736adda872badab6a80a8eb6adaa0ea3adab6a800001aed1800000000060000036ad180000adab6a80002e2edaa0
noncomputable def c1245tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x539556efae40545dbbeb9575156efae405455bbeb9475156efae50e555bbeb9000176d5a540005da3281000156d5a540000003281ea1d8bb76a1ca762edda80001568ca0400000d7695
noncomputable def c1245tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723537288616) c1245tlll c1245tllr
noncomputable def c1245tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x539556d5bd40545db56f5575156d5bd405455b56f5475156d5bd50e555b56f543940c7fae51d4031feb957500c7fae54e55dbbeb9575176efae50e55dbbeb901500c7fae54e5031feb9
noncomputable def c1245tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa001ae88a8e8018bc2000a6bb5038002800040e000adab5038002e2ed40e43940c5dbd51d403176f557500c5dbd54e55db56f5575176d5bd50e55db56f501500c5dbd54e503176f5
noncomputable def c1245tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1225237681909) c1245tlrl c1245tlrr
noncomputable def c1245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1225237708473) c1245tll c1245tlr
noncomputable def c1245trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x72bb8bb51b8a8e801887e2a3b8bb51bba8e9aed46e72ba6bb51bba8ee2ed46e72badab51b8a8eb6ad46eea3adab51bba870018fca72ba0062f08a870018fca729c0063f28a8e9aed46e
noncomputable def c1245trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x439576d5cdd4e55db5737475176d5cdd4e555b5737015176d5cdd5d45db5737575156d5cdc05455b5737475156d5cdd0e90000c1b72ba00621f8054000030353a4000306d0e555b5737
noncomputable def c1245trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4023981803646) c1245trll c1245trlr
noncomputable def c1245trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a1c6bb555fa871aed557ea1cdab555d4e503177372a1cdab555dca736ad55757500c5dcdc054031773747500c5dcdd0e500d77374750035dcdd5d400d77375394035dcdd0e50317737
noncomputable def c1245trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x10e90000c6353a4000318d1d80000c63ea1c006257dca7001895f5760000318fa87000695f729c001a57dca762ed5572a1d8bb555fa8762ed5572a1c001a57ca87001895f
noncomputable def c1245trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969002304855) c1245trrl c1245trrr
noncomputable def c1245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22549460791) c1245trl c1245trr
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4023981804482) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xc031701af76d6adae2ed35dadab40030000), (unpackWindows 13 3 5 0x395dea3a5475ca7750e2a1ca7290e52ba8475002a00028000), c1245t⟩
theorem c1245tlll_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tlll.values = true := by
  decide +kernel
theorem c1245tllr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tllr.values = true := by
  decide +kernel
theorem c1245tll_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723537288616) c1245tlll c1245tllr (by decide +kernel) c1245tlll_closed c1245tllr_closed
theorem c1245tlrl_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tlrl.values = true := by
  decide +kernel
theorem c1245tlrr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tlrr.values = true := by
  decide +kernel
theorem c1245tlr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1225237681909) c1245tlrl c1245tlrr (by decide +kernel) c1245tlrl_closed c1245tlrr_closed
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1225237708473) c1245tll c1245tlr (by decide +kernel) c1245tll_closed c1245tlr_closed
theorem c1245trll_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trll.values = true := by
  decide +kernel
theorem c1245trlr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trlr.values = true := by
  decide +kernel
theorem c1245trl_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4023981803646) c1245trll c1245trlr (by decide +kernel) c1245trll_closed c1245trlr_closed
theorem c1245trrl_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trrl.values = true := by
  decide +kernel
theorem c1245trrr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trrr.values = true := by
  decide +kernel
theorem c1245trr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969002304855) c1245trrl c1245trrr (by decide +kernel) c1245trrl_closed c1245trrr_closed
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22549460791) c1245trl c1245trr (by decide +kernel) c1245trl_closed c1245trr_closed
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4023981804482) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 8207653217
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380fd30c8f320fc00f100c0c303cc03f1
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcc0f0c33338fcec00f3c3
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 10767653217
noncomputable def c1247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e30c8f3230383f100c03f003c40fd
noncomputable def c1247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33f0c33f3b003cc0f3c3
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1247t⟩
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tl.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tr.values = true := by
  decide +kernel
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 12047653217
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38cce3cc800e30380fd00c80f100c03f00fc4c32
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcf0f00fcc3f3033c0cc03000f0030c0f0c3
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 17167653217
noncomputable def c1249tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffd33ff400fd003c40ff1303f40ff00ffc033f0000c003f0ccfc33ff0
noncomputable def c1249tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc03fcff38c003303fc33ceccf3b300ecc0c8300ecc3383fce
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1249t⟩
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249tl.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249tr.values = true := by
  decide +kernel
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 21007653217
noncomputable def c1250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcfce3038ccec00c3fd0fc40fd3fc003033c03f003c4c32
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1250t⟩
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  decide +kernel
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 23567653217
noncomputable def c1251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcfce3038ccec00ccf20ff4c320fc40300fc00f103f4ff2
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1251t⟩
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  decide +kernel
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 24847653217
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38cce3cc8c0e0c380fd30c80f100c03f00fc4332
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3f0f03fccfccc30f0c0c3c00f303c30f3c3
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 1807661217
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f1003f433f1ccfc4f3f1303c7c0f1000c30030003c403f1
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003cf0cefc338c0030c03b300ef03f43032cc0c830ce
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 14607661217
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd3cfc7f3f1003f403f1000c33030003c433f1
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fcc003300fcf0ce0c0c8300e0c33bf0ce
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 527677217
noncomputable def c1255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3cf0f3033c3b003c30c3323cc80fd00c00f130c8c0e
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1255t⟩
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  decide +kernel
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 1807685217
noncomputable def c1256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf033b00330c803003c4c0e
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1256t⟩
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  decide +kernel
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 3087685217
noncomputable def c1257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0cec00cc3200c003103c4c0e
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1257t⟩
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  decide +kernel
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 8207685217
noncomputable def c1258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf033b00330c803003c4c0e
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1258t⟩
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  decide +kernel
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 14607701217
noncomputable def c1259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300300fcc3230380ce03c400d00c0c3000c40cd
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1259t⟩
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  decide +kernel
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 14607709217
noncomputable def c1260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00c03f033800e303800303c803230c80f100c0c3003343f2
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1260t⟩
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  decide +kernel
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 14607717217
noncomputable def c1261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30380cec00c0cd00c0c3003c4c32
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1261t⟩
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  decide +kernel
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 14607733217
noncomputable def c1262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80f103343cd3cc0cf000c0c300cc0ff0
noncomputable def c1262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc30f3c300ff0033038f0e033b303
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1262t⟩
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tl.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tr.values = true := by
  decide +kernel
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 14607749217
noncomputable def c1263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc80cd0f34c3233c0ff000c0c303cc00f1
noncomputable def c1263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0c3cf0c03f033b0030fc8c0e3c3b303
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1263t⟩
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tl.values = true := by
  decide +kernel
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tr.values = true := by
  decide +kernel
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 14607757217
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc80cd0f3403233c0ff000c0c303cc00f1
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cff303c30f3c3033b0030fc8c0e3c38303
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 14607781217
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3230f40fdc3f40f100c0c30f0c70f1
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff00300fccce30380cec33bcce
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 14607789217
noncomputable def c1266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30380cec00c0fd00c0c3003c4c32
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1266t⟩
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  decide +kernel
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 14607797217
noncomputable def c1267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c1267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03fc0fcc3f333bcce30380cec33b003
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1267t⟩
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tl.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tr.values = true := by
  decide +kernel
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 14607821217
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4ff1ffc40fdc3c43f100c0c3003c73f1
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff33b00300ff0cef0c8c0e0338cce
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 14607829217
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e033b00303f4c3200c0c3003c43f2
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
