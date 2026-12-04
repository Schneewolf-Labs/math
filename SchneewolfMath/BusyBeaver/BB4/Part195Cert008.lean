import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part195
noncomputable def c1167M : Machine 4 := unpackMachine4 2200639217
noncomputable def c1167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf40f133c4ff1c3c33f000c3030ccc0331
noncomputable def c1167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3cfce03ccc0f3c38cce03c83f230383ce
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1167t⟩
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tl.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tr.values = true := by
  decide +kernel
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 5214887257
noncomputable def c1168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f3338003030c0f20fc803100c000c03c4c0e
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1168t⟩
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  decide +kernel
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 5278895217
noncomputable def c1169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f33380c3003403003c43f2
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1169t⟩
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  decide +kernel
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 5854887277
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f230cbc320fcb0f100c0c0c03c7032
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3c0f3ffc8ccef33b0f3
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 5854887337
noncomputable def c1171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce03cc0f100c000c30303f2
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1171t⟩
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  decide +kernel
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 5854887457
noncomputable def c1172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce03cc0f100c0c3cf0c43f2
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1172t⟩
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  decide +kernel
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 5854887477
noncomputable def c1173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce03cfc3200c0c3c03c43f2
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1173t⟩
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  decide +kernel
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 5854887537
noncomputable def c1174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f03cc3f333383f10fc8fce3ff0cfc0ff0c3c00c03f003f00f1
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1174t⟩
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  decide +kernel
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 5918895217
noncomputable def c1175t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc030f03f3830ce00f380f330c03433f10ffc400f1000c0c0300c3c403f2
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1175t⟩
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  decide +kernel
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 10270887217
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ce20001038000006538200003538e08000398e38289ce0000e0a713800038200000000600000000328139ce0000e0a3388000382
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e60021d1c003810e64e000001a9c7c00021cc71f3ce200226e8003806a9ba9c66000228807980038aa01e6043a2c8003a1cc9ba
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939537686) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x8721cc00d400200018000), (unpackWindows 9 3 5 0x4e3301e719c4f38ce2789ce739c0038000), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939537686) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 14366911217
noncomputable def c1177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f000c0ce33383030fc80cd0f34cf000c0c3003c400e
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1177t⟩
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  decide +kernel
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 15006911217
noncomputable def c1178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbccd0f340f100c3c3033c0ccd
noncomputable def c1178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf3f0ffc330338cce30cc333
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1178t⟩
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tl.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tr.values = true := by
  decide +kernel
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 14110919257
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd0f373cdc3370f10334ccdc0c7cf03033c3000c0c3033c00f1
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffccfcc3f0cfcf3f00fcccef338ff20fcb3f2f03b03f
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 14110919277
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c32cf34fcdff340f1c3c7cf000c0cf030303cd
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffccfcf3ffcfcccef338ff20fcb3f2ffc833f
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 14110919457
noncomputable def c1181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f2333833ff0c40f100c0cf030f03cd
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1181t⟩
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  decide +kernel
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 14494951217
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33233c83cd03c4ccd3f37cf03fc3f3000c3c3033c3ff0
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3fff3800330fcccef33830e3fcbc0efc38fce
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 15134951217
noncomputable def c1183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3433233340f10fc43cd3fc0cf0f3c3f3000c3c3003c3ff0
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc0333f3bfce30fff0e333bc0e0fc8ff20c3bcce
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1183t⟩
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tl.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 15326951217
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c83f23f34ccd0f34332ffc3cf03fc3f3000c3c3033c00f1
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc3f300cc0f330ffcce3f3bf0ef03830e333bfce
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 14110975237
noncomputable def c1185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40f1c3c43fdc030ccc00c0cf0f3c3ccc
noncomputable def c1185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fffc8cce0fcb3f23fcbcce
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1185t⟩
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tl.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tr.values = true := by
  decide +kernel
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 14110975457
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7cfcf0c40f1f3c3c3c00c3c3033c0cfc
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffcce0cfcf3ffff43f2f3f43fd3ff4cce
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 14110983217
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c0cf0f3c00f1
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccce3ff7ffd0fcbcce
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 14110999237
noncomputable def c1188tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00cfc030f3f0fcfc3c00c0c3c3f0f0000c30030f00c033f0
noncomputable def c1188tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff4f3fdfcff40ffd3c3c7f0f1fc33000f1f03c403fd
noncomputable def c1188tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c1188tll c1188tlr
noncomputable def c1188trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc33ce3cf3bf3cefcfc830ceffff403f23cfcbf0ce
noncomputable def c1188trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffff0ff0cffcf3ff3fcffff3ffccfc0f3f0fcfc30ff
noncomputable def c1188tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62271) c1188trl c1188trr
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1188t⟩
theorem c1188tll_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tll.values = true := by
  decide +kernel
theorem c1188tlr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tlr.values = true := by
  decide +kernel
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c1188tll c1188tlr (by decide +kernel) c1188tll_closed c1188tlr_closed
theorem c1188trl_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188trl.values = true := by
  decide +kernel
theorem c1188trr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188trr.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62271) c1188trl c1188trr (by decide +kernel) c1188trl_closed c1188trr_closed
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 14110999257
noncomputable def c1189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c4cfdf3f7c0c00c3c3033c3031
noncomputable def c1189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3f0cfcccef3c83f2f038c3f
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1189t⟩
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tl.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tr.values = true := by
  decide +kernel
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 14110999277
noncomputable def c1190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c32cff4ffdfff40f1c3c7cf000c0cf0f0303fd
noncomputable def c1190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffccfcf3ffcfcccef338ff20fcb3f2ffc833f
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1190t⟩
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tl.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tr.values = true := by
  decide +kernel
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 14110999337
noncomputable def c1191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fc3fd0fc8cce3033c0c00c0cf000300f1
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1191t⟩
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  decide +kernel
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 14110999377
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c40fd33f4cf000c0c30f0c3c0c
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30ffc3f0cfccce0fc8c0ef03803f
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 14110999457
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40f10ff7c3c00c0cf0f3c3c31
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff3f33fc33f0fc8ccef338f3f
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 14110999537
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff0ff000c0cf00fc3c3c
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3f3833f33fc3f203c43f10ff4cce
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 14110999577
noncomputable def c1195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8cce0cfc0f100c0cf0f0f03fd
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1195t⟩
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  decide +kernel
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 14303039217
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203f43fd03c8ff000c0c3033c00f1
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3c300fcfce0338cce0f38303
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 15646895217
noncomputable def c1197t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc00ff00f380f0300f0c300d00fc800f1000c0c0300c3c430ce
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1197t⟩
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197t.values = true := by
  decide +kernel
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 16094919217
noncomputable def c1198tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4c3103c70f1f3c0ff000c0c3033c3ff0
noncomputable def c1198tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb3cd3f343f2c334ccdffc4c0d03343cd
noncomputable def c1198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1198tll c1198tlr
noncomputable def c1198trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccfceff3b033f3383ce033b0ce333b3ce
noncomputable def c1198trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0cff33f3ccc03fc0fcf3f
noncomputable def c1198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1198trl c1198trr
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1198t⟩
theorem c1198tll_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tll.values = true := by
  decide +kernel
theorem c1198tlr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tlr.values = true := by
  decide +kernel
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1198tll c1198tlr (by decide +kernel) c1198tll_closed c1198tlr_closed
theorem c1198trl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198trl.values = true := by
  decide +kernel
theorem c1198trr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198trr.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1198trl c1198trr (by decide +kernel) c1198trl_closed c1198trr_closed
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 16094999217
noncomputable def c1199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdf3f43fdf0f4ff1ffc4cfd33c7c3103c4cf000c3c303fc3cf1
noncomputable def c1199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff0ccffcef0cc3ce333bcce3f3bc3f
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1199t⟩
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tl.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tr.values = true := by
  decide +kernel
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 18078895217
noncomputable def c1200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffcc3f338cc30cffff2cfc8ff2c03403003c70f10fc8cce
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1200t⟩
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  decide +kernel
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 18078935217
noncomputable def c1201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc30cfc0cd0fc8cce03c700d00c0c300cc330d
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1201t⟩
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  decide +kernel
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 18079015217
noncomputable def c1202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccc33f0cccecff43f23f3b0fd0fc703d3fc003033c03f003c43fd
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1202t⟩
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  decide +kernel
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 18334887377
noncomputable def c1203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc800efccbc323ccbcf200c830c03c4c0c00c000cf030c32
noncomputable def c1203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f0cfc03ffc0ccc330fcc03f00cccef03bf0e000cf03
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1203t⟩
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tl.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tr.values = true := by
  decide +kernel
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 18654887237
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc338f3f2fcfcbf0f1f03c4f0f100fcbf0ccfc030f0ccf00300030c00c3c0303c03000f1
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff3f0fcfcff3ffccfc033f3ccfc0f3f3cfcff0f30cfcff3ce0cf38f3ce0c3cff3f3
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 18654887277
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f230cbc320fcb0f100c3c0c03c7032
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfccf3ffc8ccef33bcf3
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 18654887337
noncomputable def c1206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0fc8cce33cfc0c00c000c30300f1
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1206t⟩
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  decide +kernel
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 18654887457
noncomputable def c1207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f33cfcf30cfc3f2333bc3100c3c3c03c7cce
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1207t⟩
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  decide +kernel
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 18654887477
noncomputable def c1208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce33cfc3200c3c3c03c43f2
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1208t⟩
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  decide +kernel
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 18654887537
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccf33fcccce0fc43f23f3bffc0ff0ffc33f00300fc3c3cf3f00f1
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 18654887577
noncomputable def c1210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33f3338cf303c4030f0f03f2
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1210t⟩
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  decide +kernel
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 18974887377
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3bf0e3fc8cf20fcbc0e0fc4fcc03c4ccc00c00f00f30332
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cffff3f3ccff330ffc33fccffcef338fce00cccf3
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 24414887257
noncomputable def c1212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3338c0e3c380c303c833103c430c00c000c00c43f2
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1212t⟩
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  decide +kernel
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 24414887457
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130c4f3103c403c00c00f00fc033c
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3f38303030ccce3fc43f203383ce
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 24478895217
noncomputable def c1214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30cfccce0c343f23f380f10fc40f000c03300fc000d
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1214t⟩
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  decide +kernel
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 25054887277
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cb30323c0cbf0320cc3000f1000c0f00cfc033c032
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc0cf3300ffc03fcc3ccf0f3cc03830ce0c3cff0f3
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 25054887457
noncomputable def c1216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30cfccceffc43f23f3bf3103c4f3c00c0c3cf0c7cf1
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1216t⟩
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  decide +kernel
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 25118895217
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c70f000c3030ccc33f0
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc33303cc3ce3c343f23338fce
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 37287237
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1f030ccc00c3030c033ccc
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffe0ffb3fe3ff8cfecfc8ff2ffcbcfe
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 1317319257
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c3c4ccdf33703100c3c30f0300f1
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccfef3fbff20fcb3f23fcbc3e
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 2597319257
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb0f13337ccd00c703100c3c30f0300f1
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc3e33fbcfe3fcbff2f3c83f2cfc8c3e
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 3877319257
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ccdf334032c0c40f100c3c30f0330f1
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc3e33fbcfecfc8ff233cbcf20fcbff2
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 7717319257
noncomputable def c1222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccfe003c3f233cbcf2f0f8ccd03c40cdf03003030c3c30c0c7ccd
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1222t⟩
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  decide +kernel
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 8997319257
noncomputable def c1223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30c7c3103c7c0c00c3c303033031
noncomputable def c1223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccfef3fbc3e33cbcf20fc80fe
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1223t⟩
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  decide +kernel
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 10277319257
noncomputable def c1224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ff0f8cfef3cbc3233c83f2f3340f13337c0c00c3c30c0c4c32
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1224t⟩
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  decide +kernel
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 14117319257
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370f103370cdf03303100c0c30f0c00f1
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccfef3f803f3fcbff2f3c83f2cfcbc3e
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 15397319257
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd33c80f1c3c4ccdf03303100c3c303030c31
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff0fe33fbcfeffcbc3e0fcb3f23fc80fe
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 16677319257
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8ccdf334c32c0c40f100c3c30f0330f1
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff0f8cfef3f8ff2f3c83f2cfcbff2
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 20517319257
noncomputable def c1228tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1d544000d5da0000734d3576800754034d5d8001d500d3485c00754d34d2170000034d3576000774085748f0775200d857281dd48d3615ca001d50000080c0000000000c015455000003001dd4800215ca001dd3615d23c
noncomputable def c1228tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d500d5d8450077408573d24754800d35e3500754d8573c84754800035e351d520d34d78d4000034d5c50100000d35760747548000005011d52003615de0754834d85778000000003140401d50215cf21
noncomputable def c1228tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128952098641784) c1228tll c1228tlr
noncomputable def c1228trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x78573dd560001e15cf75d8000734d5d5161d5440000545800070000d5160075400054488775234d84a5d0000000c51c08775200084a5d1d54400036954000734d5da551dd4803612974000035714702
noncomputable def c1228trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d48a00d3618775228d34d861dd48a0000218700060d34d357c01da34d34d5f75228000d861c755800034d5f00060034d357d521e00d3613754878000084dd521e0003613754878d34d84dc01da00d34d5f
noncomputable def c1228tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 374220500503823) c1228trl c1228trr
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2049606799177) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0xd36100d8400213615c085734d5cd34d00d34000d0000c0000), (unpackWindows 7 3 6 0x1dd0075477521d54475480001c0000), c1228t⟩
theorem c1228tll_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tll.values = true := by
  decide +kernel
theorem c1228tlr_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tlr.values = true := by
  decide +kernel
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128952098641784) c1228tll c1228tlr (by decide +kernel) c1228tll_closed c1228tlr_closed
theorem c1228trl_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228trl.values = true := by
  decide +kernel
theorem c1228trr_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228trr.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 374220500503823) c1228trl c1228trr (by decide +kernel) c1228trl_closed c1228trr_closed
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2049606799177) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 23077319257
noncomputable def c1229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfec0fc3f233cbcf2f0f80f13337c0c00c3c30c0c7ccd
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1229t⟩
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  decide +kernel
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 2597359257
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c3c4ccdf33703100c3c30f0300f1
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff3f830f3c3fc3e0fc8ff2ffc8cfe
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 3877359257
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2f3340f2c3c80f1c3c7c0c00c3c30c0c4ccd
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fcfe0c3f30f30fbc3ecfc8ff2ffc8cfe
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 7717359257
noncomputable def c1232tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2da37bdf60eb68def7d83ada01bdf60eb680037d802da01bdf61ab6806f7d8000e3b4a8d0076bed240c0000fb4a0700003ed218000000000601ab6800018001da0001030003bed2a34
noncomputable def c1232tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1d6f7becd4ed5bdefb353b5637becd40058defb3501d637becd4005bdefb353b56000ecd400000032810001690ca05ab6bdef7d802daf7bdf60eb6bdef7d83b500000a04075806fb35
noncomputable def c1232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1835710478296) c1232tll c1232tlr
noncomputable def c1232trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1dafb656880003ed95c2000f690da58ed58000696000e000da5807680055a200000194e080083df6cc901e8f7db32407a0df6cc93b5037db3240080df6cc93b50f7db3240004865382
noncomputable def c1232trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3bdf692f01daf7da4bc0038df692f3b56f7d9b98076807692f0000f7da4bced58df66e60016f7d9b980058df66e6000efb6574807580766e601d637d9b98075bdf66e6
noncomputable def c1232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955094482) c1232trl c1232trr
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32749612233) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1efb0df600ecfb49ef78def00df690c0018000), (unpackWindows 6 3 5 0x769dab01d6002c0038000), c1232t⟩
theorem c1232tll_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232tll.values = true := by
  decide +kernel
theorem c1232tlr_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232tlr.values = true := by
  decide +kernel
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1835710478296) c1232tll c1232tlr (by decide +kernel) c1232tll_closed c1232tlr_closed
theorem c1232trl_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232trl.values = true := by
  decide +kernel
theorem c1232trr_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232trr.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955094482) c1232trl c1232trr (by decide +kernel) c1232trl_closed c1232trr_closed
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32749612233) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 8997359257
noncomputable def c1233tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38e0e835000e384e0d40004e0e2810000000ca040003a0e2813b56000e0d4076c1d09b801db09c26e0076800040c00000000601ab6800018001da01c26e0ed40000281
noncomputable def c1233tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x109c1c7c076807072f000f3839a5807680055a200010741c7c0038003696000e3839a5800041c5382000f384e0d400000653823b560001a58003ba0e696
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1000421429) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1384dd098e1384e107400384e0e741c38380018000), (unpackWindows 4 3 5 0x1da76ac0038000), c1233t⟩
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tl.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tr.values = true := by
  decide +kernel
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1000421429) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 10277359257
noncomputable def c1234tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfcd601c638007ac638ed8fcd6000e38007d8078ed800000000601ed7800018001de000103007a8e38ed8
noncomputable def c1234tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf1c77154ff9c631c2d3bda000f0f4ff98071c2dfcd718c6380ef400002810000000ca04ff98e31c2d
noncomputable def c1234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4343703214304) c1234tll c1234tlr
noncomputable def c1234trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1fe3c767880038f16dbe000f8ee3f68003800379600000194e0800077163823bda0001e5807780056a2
noncomputable def c1234trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ff18e2d3c0778078b3701fe38e2d3c003c716afe3fe601e17d8ff98e385f63fe718e17d800063b8b1f
noncomputable def c1234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34300090850) c1234trl c1234trr
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955374701) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x11c7478ee3b88c7038e003c46311c6201c40018000), (unpackWindows 6 3 5 0x7f9ff301de77b40038000), c1234t⟩
theorem c1234tll_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234tll.values = true := by
  decide +kernel
theorem c1234tlr_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234tlr.values = true := by
  decide +kernel
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4343703214304) c1234tll c1234tlr (by decide +kernel) c1234tll_closed c1234tlr_closed
theorem c1234trl_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234trl.values = true := by
  decide +kernel
theorem c1234trr_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234trr.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34300090850) c1234trl c1234trr (by decide +kernel) c1234trl_closed c1234trr_closed
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955374701) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 16677359257
noncomputable def c1235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff0fbcf20fc8cfef3340f13337c0c00c3c30c0c4cf2
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1235t⟩
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  decide +kernel
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 21797359257
noncomputable def c1236tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca0400046512816adb28ca910ed400002815b500000a040768072a446ada01ca910076800040c00000000601ab680001806ada0001030076ca32a44
noncomputable def c1236tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b683945f24eda46517c93b68000df256da00037c93b683945f24003c6519353b5719464d4ed58e519355b56000e4d40038e519355b5639464d56d5c651935
noncomputable def c1236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019383658805) c1236tll c1236tlr
noncomputable def c1236trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b56000daf8ed58e516be01da0015689ab680055a23b56000daf80038003696000e3945a58ed5800069600000194e080004a253825b560001a58003c651696
noncomputable def c1236trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x76ca328af6adb28ca2bc0004a3289f01da01ca2bdab680728af6ada01bd748076ca2f5d23b571945af96d5c6516be01da01bd749ab6ca2f5d2
noncomputable def c1236tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569154471614) c1236trl c1236trr
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1570421151689) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x251900728ca239440018000), (unpackWindows 6 3 5 0x1ab680ed5b5676ac0038000), c1236t⟩
theorem c1236tll_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236tll.values = true := by
  decide +kernel
theorem c1236tlr_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236tlr.values = true := by
  decide +kernel
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019383658805) c1236tll c1236tlr (by decide +kernel) c1236tll_closed c1236tlr_closed
theorem c1236trl_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236trl.values = true := by
  decide +kernel
theorem c1236trr_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236trr.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569154471614) c1236trl c1236trr (by decide +kernel) c1236trl_closed c1236trr_closed
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1570421151689) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 23077359257
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f2fc334f0f2f03c400f1303c4f0cdfcc30330c3cc30f00c000c3f030fc033c031
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33fff3f83cfe3f3f8333ffc3f830fe3c3fbf3f20cfc8f3f2fc0f80cfe
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 2597399257
noncomputable def c1238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef03c3f233cbcf2f0f80f133f7c0c00c3c30c0c7cfd
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1238t⟩
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  decide +kernel
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 3877399257
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfdf3f7032c0c40f100c3c30f0330f1
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc3e33fbcfecfc8ff233cbcf20fcbff2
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
noncomputable def c1240M : Machine 4 := unpackMachine4 7717399257
noncomputable def c1240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fbc0f0fc8cf2f3cbc3e33f703103c4c0c00c3c30f033cfd
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1240t⟩
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  decide +kernel
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 10277399257
noncomputable def c1241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fbc0f30fbcf20fcbc3ef3f40f133f7c0c00c3c30c0c4cf2
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1241t⟩
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  decide +kernel
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 14117399257
noncomputable def c1242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef0fc3f233cbcf2f0f80f133f7c0c00c3c30c0c7cfd
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1242t⟩
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  decide +kernel
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 15397399257
noncomputable def c1243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbcfe0fc8cf2f3cbc3e33f7c3103c7c0c00c3c30c0c7cfd
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1243t⟩
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  decide +kernel
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 16677399257
noncomputable def c1244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fbc3f0fc8cf2f3cbc3ef3f40f133f7c0c00c3c30c0c7c32
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1244t⟩
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  decide +kernel
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 21797399257
noncomputable def c1245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef0fc3f233cbcf2f0f80f133f7c0c00c3c30c0c7cfd
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1245t⟩
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  decide +kernel
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 23077399257
noncomputable def c1246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0fbcf20fc8cfef3f40f133f7c0c00c3c30c0c4cf2
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1246t⟩
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  decide +kernel
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 3877439257
noncomputable def c1247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f233f7cfd33cb03103c4c0c00c3c30f0330f1
noncomputable def c1247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fcfe0f3f3cf03fb0fe3fcbff2f0f8cfe
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1247t⟩
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tl.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tr.values = true := by
  decide +kernel
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 8997439257
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38e2e8b5000e38ce2d40004e2e2810000000ca040003a2e2813b56000e2d4076c5d19b801db19c66e0076800040c00000000601ab6800018001da01c66e0ed40000281
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x119c5c7c076807172f000f38b9a5807680055a200011745c7c0038003696000e38b9a5800045c5382000f38ce2d400000653823b560001a58003ba2e696
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1000552629) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x138cdd198e338ce31744038ce2e745c38b80018000), (unpackWindows 4 3 5 0x1da76ac0038000), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1000552629) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 15397439257
noncomputable def c1249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0fbcf20fc8cfef3f40f133f7c0c00c3c30c0c4cf2
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1249t⟩
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  decide +kernel
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 16677439257
noncomputable def c1250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfe0fcbc3ef3f8cf233f7cfdc0c4030f0c3c0c03c7cf2
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1250t⟩
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  decide +kernel
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 37287277
noncomputable def c1251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef3f8ff20fcb3f2ffcb03230c80f100c3c0cc3c7c32
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1251t⟩
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  decide +kernel
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 101287297
noncomputable def c1252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec00cff2ffc8cfec3c43f200c3c0c03c73f2
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1252t⟩
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  decide +kernel
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 165295297
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb0f13337ccdf03003100c3c30c0300f1
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300333fbcfe000fff20fcb3f23fc8c3e
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 165303297
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdc3c700d333403100c3c30f0300f1
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300330f8cfef3f8ff2c3c83f2cfcbff2
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 165311297
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370f103370cdf03003100c0c30f0c00f1
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec00f03e30f8cfe3fcbff2c3c83f2cfc803e
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 165335297
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3430cdc03c70031003c7c0f1c0c33f00c00c30f030000c300303c033c30c
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3c030ff0fe0c3fb30fef000cf3f2fcfcb03f2f03c803f2f0fcb303e
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 165343297
noncomputable def c1257tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3c5401e2dd7b150078b758aba000f1140788f166a977623c59aa76ea00039e18a900000a0407d8f1673477763c59cd0078800050c000000006015d88000180776200014300000003281
noncomputable def c1257tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xfb70078a5beedc01e296cf1500004033edc01cfb4bbb70073ed2ec54000100c003e2cddc6dbbb8b37718f150005ea28aba00022580038003896ec540017a8b6ee80038ce
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf03c580018000), (unpackWindows 12 3 5 0xdbbb1575ddd80fb776203c7bb71f6eec5478a80038000), c1257t⟩
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tl.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tr.values = true := by
  decide +kernel
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 165351297
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3cd03ccb30cd003c430cd00f34f00cfc03030f0000c0f030cc3c30031
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fbc003f0cf830fe3c3fbf3f2cc0f803f2ffccbc0f20cfc8033e
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 165375297
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c3c4cfdf3f403100c3c30f0300f1
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ccfef3fbff20fcb3f23fc8c3e
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 165383297
noncomputable def c1260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70f1f0f4cfd00c7c3100c3c30f0300f1
noncomputable def c1260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300330f8cfef3f8ff2c3c83f2cfcbff2
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1260t⟩
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  decide +kernel
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 165391297
noncomputable def c1261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c3c4cfdf3f403100c3c30f0300f1
noncomputable def c1261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f0f8cfef3fbff20fcb3f23fc8c3e
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1261t⟩
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tl.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tr.values = true := by
  decide +kernel
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 229287297
noncomputable def c1262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb003ffcb3f23fc8cfef0c803230c80f100c3c0cc3c43f2
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1262t⟩
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  decide +kernel
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 293287297
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf003ffc8cfef3f83f2cfc80f100c3c0cc3c4ff2
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 421303297
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f1003700df03003100c0c30f0c00f1
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec00fff230f8cfe0fcb3f2f3340f2c3c8ff2
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 421311297
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c40cdc337c0c00c0c30f0c00f1
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c0f8cfef3fbff20fcb3f23fc803e
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 421335297
noncomputable def c1266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc33c0c0c30f0c0cc0f3000c0c30f0c3f30
noncomputable def c1266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3c00f303030c3f20334ccdf334cfe
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1266t⟩
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tl.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tr.values = true := by
  decide +kernel
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 421343297
noncomputable def c1267tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30d0c334f30c030c400f13ccc0f00c000c0f0303f0c0fc0c
noncomputable def c1267tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0c3f330fc003f300fc3030f0f830fe003c803f20c0f83cfe
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1267t⟩
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tl.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tr.values = true := by
  decide +kernel
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 421375297
noncomputable def c1268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fb00333f7cfd0fcbc0c03c7c3000c0c3030300fd
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1268t⟩
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  decide +kernel
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 421383297
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300333fbcfef3f40fd33f43f230f7c3103c7c3000c0c30f033c3d
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 421391297
noncomputable def c1270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfec00cc3ef3f43f2f0f80f103f7c3000c0c30f030cfd
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1270t⟩
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  decide +kernel
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 485287297
noncomputable def c1271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec00c3f203f8cfe30c7c3100c0c0cf0300f1
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1271t⟩
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  decide +kernel
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 549287297
noncomputable def c1272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c3f233f8c3200c3c0c03c7c32
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1272t⟩
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  decide +kernel
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 1893287297
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f233c7cf1cfcbccc03c7c0c00c303033330f1
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff00c00fc03fffec00f3fef3f83fe3ff8c03
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 4453287297
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8c32f0c83f2c3c403200c3c0c03c7032
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0fc00cc03ffc8cfef3fbc03
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 5733287297
noncomputable def c1275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f300fc03003ccfe000c0f100c3c0c0fcb003
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1275t⟩
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  decide +kernel
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 8293287297
noncomputable def c1276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff00f003300c00f33f80f10fc8c0c00c000cf030003
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1276t⟩
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  decide +kernel
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 12133287297
noncomputable def c1277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f300fc03003ccfe000c0f100c3c0c0fcb003
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1277t⟩
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  decide +kernel
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 15973287297
noncomputable def c1278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcc03f3fb003f00c0fe03c43f230c40303033c0cf0c4cfe
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1278t⟩
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  decide +kernel
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 17253287297
noncomputable def c1279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc03c00cc0300ffc320fc80f100c3c0c30c8cfe
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1279t⟩
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  decide +kernel
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 18533287297
noncomputable def c1280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc03f00c03f0fc8cfe00c3c0c03c7003
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1280t⟩
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  decide +kernel
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 24933287297
noncomputable def c1281tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f233f8ffef333fcc00c3c0cfc300f1
noncomputable def c1281tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3fc0c0c3c30f303300fc030c0cf03
noncomputable def c1281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1281tll c1281tlr
noncomputable def c1281trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfcc3ff0fc33fff0c03f0f0f3c33f0f03f
noncomputable def c1281trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfffcfc0ffc3ffcff
noncomputable def c1281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3903) c1281trl c1281trr
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1281t⟩
theorem c1281tll_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tll.values = true := by
  decide +kernel
theorem c1281tlr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tlr.values = true := by
  decide +kernel
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1281tll c1281tlr (by decide +kernel) c1281tll_closed c1281tlr_closed
theorem c1281trl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281trl.values = true := by
  decide +kernel
theorem c1281trr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281trr.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3903) c1281trl c1281trr (by decide +kernel) c1281trl_closed c1281trr_closed
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 741295297
noncomputable def c1282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcfe00cfff2cfc8ff233fb0cdc3c40cdf03003030c000c03c43f2
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1282t⟩
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  decide +kernel
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 741303297
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f1003700df03003100c0c30f0c00f1
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec0cfff230f8cfe0fcb3f2f3340f2c3c8ff2
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 741311297
noncomputable def c1284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333fbcfeffcb3f23fc803ec3370f10337c0c00c0c3003c43f2
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1284t⟩
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  decide +kernel
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 741335297
noncomputable def c1285tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7aa366d9aa22a8d9b66a804a201d9aa1ea880766a88aa201d9aa0077d9b66a8000166d2471ea8800050c8aa200014322a4800018000000000601ea4800018001de000143007780766a8
noncomputable def c1285tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xef50003b255454000ec94000000328104a366d94d000059b66c80000db34a04077d9b65347aa366d94d22a8807653401de01d94d1ea8807653404a201d94d22a8d9b6534
noncomputable def c1285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79685183144) c1285tll c1285tlr
noncomputable def c1285trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe000de580038ecd79600000194e0a51536cdb450024db36d1400059a53823bd4db36d165150ecdb4500243b36d14ef50ecdb45000e3b368f4003b6cda3d54543b36d1551536cdb45
noncomputable def c1285trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x151536cd8db9454db3636e5150ecd8db3bd43b3636d5150ecd8db3bd4db3636cef500038db5454000e36c0090ecd8d33bd4000120d51500004830024db3634e51500038db
noncomputable def c1285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996988822) c1285trl c1285trr
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548257798949) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2cdb00766d9a3b340018000), (unpackWindows 10 3 5 0x902518aa2f544077ca2a545477a80038000), c1285t⟩
theorem c1285tll_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tll.values = true := by
  decide +kernel
theorem c1285tlr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tlr.values = true := by
  decide +kernel
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79685183144) c1285tll c1285tlr (by decide +kernel) c1285tll_closed c1285tlr_closed
theorem c1285trl_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trl.values = true := by
  decide +kernel
theorem c1285trr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trr.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996988822) c1285trl c1285trr (by decide +kernel) c1285trl_closed c1285trr_closed
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548257798949) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 741343297
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4c0cd0ccc733313ccc4330cccc33300c000c330303c030f30c
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3f03cf3cfe300cfc033333fbccfe00fc830fe033f83cfe
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 741375297
noncomputable def c1287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333fbcfe3fc83f2cfcbff203f40f1c3c4c0c00c0c30f0330fd
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1287t⟩
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  decide +kernel
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 741383297
noncomputable def c1288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccfef3f8ff20fcb3f2ffc80fdc3c4c3df0c403030c3c0c03c70fd
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1288t⟩
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  decide +kernel
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 741391297
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c40fdc3f7c0c00c0c30f0c00f1
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f0f8cfef3fbff20fcb3f23fc8c3e
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 741431297
noncomputable def c1290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb033ffcb3f23fc8cfec3f70f103f7c0c00c0c3003c43f2
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1290t⟩
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  decide +kernel
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 805287297
noncomputable def c1291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333fbcfe03f8ff2ffcb0fe0fc80f1c3c7c0c00c0c0c30c73f2
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1291t⟩
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  decide +kernel
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 869287297
noncomputable def c1292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec0cfff2cfc8ff233f8c32f0c80f100c3c0cc3c43f2
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1292t⟩
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  decide +kernel
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 933287297
noncomputable def c1293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cfcfeffc8cfec0cc3f2cfc80f100c3c0cc3c4ff2
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1293t⟩
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  decide +kernel
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 1061303297
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd033400dc0370cd03c7c0c00c4cf000c3c30f3c30f1
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec0ccc3e3fcbff233fb0f20fcbfcdcf34fcd03cb3f2
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 1061311297
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f370f10f373cd3033c0c00c0cf0f3c00f1
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c3f8cfef3fbff20fcb3f23fc80fe
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 1061343297
noncomputable def c1296tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0f0f03f3c0f330000c0f0303f0c0ff30
noncomputable def c1296tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3400f100c34ff0c3c030fc0c3cc300c31
noncomputable def c1296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1296tll c1296tlr
noncomputable def c1296trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f8303e0f0f800f20f33433cd0ff3403f2
noncomputable def c1296trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fcfccf3f0fcfcf33f00cfcc33f0ccfc0f3
noncomputable def c1296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c1296trl c1296trr
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1296t⟩
theorem c1296tll_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296tll.values = true := by
  decide +kernel
theorem c1296tlr_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296tlr.values = true := by
  decide +kernel
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1296tll c1296tlr (by decide +kernel) c1296tll_closed c1296tlr_closed
theorem c1296trl_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296trl.values = true := by
  decide +kernel
theorem c1296trr_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296trr.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c1296trl c1296trr (by decide +kernel) c1296trl_closed c1296trr_closed
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 1061383297
noncomputable def c1297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccfef3fbffd0ff4ffd0fc8cfd03c7c3df03003033c3cf0f0c7cfd
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1297t⟩
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  decide +kernel
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 1061391297
noncomputable def c1298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fb033fff43f233f80f10ff7cf000c0cf0f030ffd
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1298t⟩
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  decide +kernel
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 2405287297
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2f3300f100c3c0c33330f1
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3ffbffec0cc3feffc8cfef3fb3fe
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 4965287297
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c8cf1f3c4032f3300f100c3c0c33330f1
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03f3fe3ffbffe33fbcfecfc8ff2ffc83fe
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 6245287297
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2f3300f100c3c0c33330f1
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fffe00cf0330ffb3feffc8cfef3f8ffe
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 10085287297
noncomputable def c1302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130c7c3103c4ccc00c0c0cf033ccc
noncomputable def c1302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3ffbffec0cfcfe0fc80fe33f83fe
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1302t⟩
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tl.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tr.values = true := by
  decide +kernel
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 11365287297
noncomputable def c1303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fffec0cc3fe0fc8cfe3ff8c3233c7cf1f330030f030ccc03c7c32
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1303t⟩
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  decide +kernel
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 16485287297
noncomputable def c1304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2c3c4cf1f3c7ccc30c7c0c00c0c0c33300f1
noncomputable def c1304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0ff3fe3ffbffe33fbcfeffc80fec3f83fe
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1304t⟩
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tl.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tr.values = true := by
  decide +kernel
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 17765287297
noncomputable def c1305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fc8cf1f3c4c32f3300f100c3c0c33330f1
noncomputable def c1305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcffefffb033f3f83fe3fcbff233fb3fe
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1305t⟩
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tl.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tr.values = true := by
  decide +kernel
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 22885287297
noncomputable def c1306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf03f3ff8cfe0ffbffef3c40f133c4ccc00c3c0cf3303f2
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1306t⟩
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  decide +kernel
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 1189295297
noncomputable def c1307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233c8ccdf3340f2f0300f100c3c30c0330f1
noncomputable def c1307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cccfef3f8033ffc8c3e0fcb3f23fcbc3e
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1307t⟩
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tl.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tr.values = true := by
  decide +kernel
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part195
