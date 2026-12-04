import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part144
noncomputable def c1282M : Machine 4 := unpackMachine4 7695028457
noncomputable def c1282tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030cc33c303f0c3fc303c0c3f030000c03030cc0c03c30
noncomputable def c1282tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf030300ccc0303c0cfccc330f00ccc333303ccc33cf0
noncomputable def c1282tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246576) c1282tlll c1282tllr
noncomputable def c1282tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1333c400f1303c7c0f1300c4cc31ccc30f30cfcc30c331
noncomputable def c1282tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f7c0fd0c3f730fdff3c400fd0f3c73cf13f3c4c0fd
noncomputable def c1282tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c1282tlrl c1282tlrr
noncomputable def c1282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c1282tll c1282tlr
noncomputable def c1282trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f20cfcbfcfd30ff7c3fd0f3f73cfd033f4ccfdf33f4fcfd
noncomputable def c1282trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33830ce3c33bf0cecffc8fff23cfcbf3f20ffcbfff2
noncomputable def c1282trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1282trll c1282trlr
noncomputable def c1282trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00f3303cf3cefcf38c00ff0f3833ceff33803ce30f3b33ce
noncomputable def c1282trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf333c0ccfc333ccccfc033cc0cf30c3fc30f0033fc0cf
noncomputable def c1282trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248847) c1282trrl c1282trrr
noncomputable def c1282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c1282trl c1282trr
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 7 3 2 0x3f3f30fc300), c1282t⟩
theorem c1282tlll_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tlll.values = true := by
  decide +kernel
theorem c1282tllr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tllr.values = true := by
  decide +kernel
theorem c1282tll_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246576) c1282tlll c1282tllr (by decide +kernel) c1282tlll_closed c1282tllr_closed
theorem c1282tlrl_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tlrl.values = true := by
  decide +kernel
theorem c1282tlrr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tlrr.values = true := by
  decide +kernel
theorem c1282tlr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c1282tlrl c1282tlrr (by decide +kernel) c1282tlrl_closed c1282tlrr_closed
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c1282tll c1282tlr (by decide +kernel) c1282tll_closed c1282tlr_closed
theorem c1282trll_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282trll.values = true := by
  decide +kernel
theorem c1282trlr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282trlr.values = true := by
  decide +kernel
theorem c1282trl_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1282trll c1282trlr (by decide +kernel) c1282trll_closed c1282trlr_closed
theorem c1282trrl_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282trrl.values = true := by
  decide +kernel
theorem c1282trrr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282trrr.values = true := by
  decide +kernel
theorem c1282trr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248847) c1282trrl c1282trrr (by decide +kernel) c1282trrl_closed c1282trrr_closed
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c1282trl c1282trr (by decide +kernel) c1282trl_closed c1282trr_closed
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 8975028457
noncomputable def c1283tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c7ff0303303133c3cf000c0c30f0c0ff0
noncomputable def c1283tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c40fdc3f7f310cc73313cc40f1
noncomputable def c1283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1283tll c1283tlr
noncomputable def c1283trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccecfc8ff2ffcbffd0ff73fd3ff43f2
noncomputable def c1283trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3ffce0f3b3ce3f3b00f
noncomputable def c1283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1283trl c1283trr
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1283t⟩
theorem c1283tll_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tll.values = true := by
  decide +kernel
theorem c1283tlr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tlr.values = true := by
  decide +kernel
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1283tll c1283tlr (by decide +kernel) c1283tll_closed c1283tlr_closed
theorem c1283trl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283trl.values = true := by
  decide +kernel
theorem c1283trr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283trr.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1283trl c1283trr (by decide +kernel) c1283trl_closed c1283trr_closed
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 10255028457
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703100c0c3030300f1
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cccef338ff2f0c83f2cfcbff2
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 14095028457
noncomputable def c1285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f333bcce3fc83f2cfcbff203f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1285t⟩
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  decide +kernel
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 15375028457
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43f2c3f4c3d03f4cfd03c703130c7c3000c0c3030330f1
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff00fcfceff3b03f0f38ccef3380ce3fcbff2c33b3ce
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 16655028457
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703100c0c3030300f1
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccef338ff2f0c83f2cfcbff2
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 20495028457
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f4c3fd003c43fcc300c40ff10c0300ff03ffc0f0f0000c330303cfc033cc
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fffcfff00fffc03ff03ffc3ff03f38f0ce3cf3833f233ff43ffd0ffc8ffce
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 21775028457
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c0c00c0c303033031
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccef338ff2c3f43f2cfcbff2
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 1311028457
noncomputable def c1290tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3033c0c33300f000c303030c30f0
noncomputable def c1290tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7cf103c70f133c43f1
noncomputable def c1290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1290tll c1290tlr
noncomputable def c1290trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbcf203f70fd33c83f2
noncomputable def c1290trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fc0f333bcce303c30f
noncomputable def c1290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1290trl c1290trr
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1290t⟩
theorem c1290tll_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tll.values = true := by
  decide +kernel
theorem c1290tlr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tlr.values = true := by
  decide +kernel
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1290tll c1290tlr (by decide +kernel) c1290tll_closed c1290tlr_closed
theorem c1290trl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290trl.values = true := by
  decide +kernel
theorem c1290trr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290trr.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1290trl c1290trr (by decide +kernel) c1290trl_closed c1290trr_closed
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 2591028457
noncomputable def c1291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c30fcc3cccecfc8ff2f33b0fdc3c40fdc0c403030c0c0c03c43f2
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1291t⟩
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  decide +kernel
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 3871028457
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3c8c32c3f4032f0c80f1c3c4c0c00c0c30c0c40fd
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0fc03c30fcc3cccef33bff2cfc8ff2303800f
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 7711028457
noncomputable def c1293tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c030f0cc3c03cf0cf0c33330000c33030030c33f30
noncomputable def c1293tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc4c031330c403310c0300c0cccfc03ff0cffc03c0c
noncomputable def c1293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c1293tll c1293tlr
noncomputable def c1293trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc80ffd33ff433f2333f403fd33cc400f1303f4c3fd
noncomputable def c1293trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f3ff38330f03c3cf3ce3c338fcce0cf383fce
noncomputable def c1293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1293trl c1293trr
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1293t⟩
theorem c1293tll_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tll.values = true := by
  decide +kernel
theorem c1293tlr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tlr.values = true := by
  decide +kernel
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c1293tll c1293tlr (by decide +kernel) c1293tll_closed c1293tlr_closed
theorem c1293trl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trl.values = true := by
  decide +kernel
theorem c1293trr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trr.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1293trl c1293trr (by decide +kernel) c1293trl_closed c1293trr_closed
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 8991028457
noncomputable def c1294tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0cf3c333300fcc33f300f0c33c30000c03030cc0c03330
noncomputable def c1294tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4cc3130cc4cf31000c4c031cffc0300c0f0300c31
noncomputable def c1294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1294tll c1294tlr
noncomputable def c1294trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff20c03800f200fc833f2333f4c3fd003f4c0fd033f4cffd
noncomputable def c1294trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c000f00c3c330f3f338f3ce0c338f0ce0f338ffce
noncomputable def c1294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1294trl c1294trr
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1294t⟩
theorem c1294tll_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tll.values = true := by
  decide +kernel
theorem c1294tlr_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tlr.values = true := by
  decide +kernel
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1294tll c1294tlr (by decide +kernel) c1294tll_closed c1294tlr_closed
theorem c1294trl_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294trl.values = true := by
  decide +kernel
theorem c1294trr_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294trr.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1294trl c1294trr (by decide +kernel) c1294trl_closed c1294trr_closed
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 15391028457
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f70f133c7cf1f03303100c0c3030300f1
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fffc8cce0fcb3f23fcbcce
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 16671028457
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f2c3f7c3233c80f1c3c4c0c00c0c30c0c40fd
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffc3f0cff33f333bcce3fcbff2f038c3f
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 20511028457
noncomputable def c1297tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33030cc0c03333f0cffc03c0ccc3c33f30003c33c30000c33030cccc33cf0
noncomputable def c1297tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cf40f3d330f4c03d030f4033d00fc4cf31003c4cc310f330c03130cc4003d
noncomputable def c1297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c1297tll c1297tlr
noncomputable def c1297trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf038fc0e0c03833f20ffc8f00e033c800f20c3c8c3fd303f4ccfd33ff43cf2
noncomputable def c1297trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f0fcfc0c3f000fc303f0f0fcfcce3cf38ff0e3cc383f0e3c338ffce
noncomputable def c1297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1297trl c1297trr
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1297t⟩
theorem c1297tll_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tll.values = true := by
  decide +kernel
theorem c1297tlr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tlr.values = true := by
  decide +kernel
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c1297tll c1297tlr (by decide +kernel) c1297tll_closed c1297tlr_closed
theorem c1297trl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297trl.values = true := by
  decide +kernel
theorem c1297trr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297trr.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1297trl c1297trr (by decide +kernel) c1297trl_closed c1297trr_closed
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 21791028457
noncomputable def c1298tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c0fd003c4c0f1033c4330cccc30300c000c33030cc030c031
noncomputable def c1298tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333fcccfc3cce3f338033fccfc830ce333f403f20cfc8f0ce
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1298t⟩
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tl.values = true := by
  decide +kernel
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tr.values = true := by
  decide +kernel
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 1327028457
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c4c0c00c303030c3c0c
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffc8cfef3fb3f203f70fd0fc8ff2
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 2607028457
noncomputable def c1300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbcfe3fc83f2cfcbff203f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1300t⟩
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  decide +kernel
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 3887028457
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c40fdc3f703100c0c3030300f1
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef3f8ff2f0c83f2cfcbff2
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 7727028457
noncomputable def c1302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccfef3f8ff20fcb3f2ffc80fd03c70f1f03003030c0c0cc0c70fd
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1302t⟩
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  decide +kernel
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 14127028457
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3c40fdc3f7c0cc0c7c3000c0c3030300f1
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffef0ffcfe0ffbff2cfc8ff233fb3fe
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 15407028457
noncomputable def c1304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fdc3c7c3dc3f7031f0c7c3000c0c3030300f1
noncomputable def c1304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffef0ffcfe0ffbff2cfc8ff233fb3fe
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1304t⟩
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tl.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tr.values = true := by
  decide +kernel
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 16687028457
noncomputable def c1305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccfef3f8ff20fcb3f2ffcb0fdc3c40fdc0c403030c0c0c03c7c32
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1305t⟩
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  decide +kernel
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 21807028457
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd0ff4cfdf3f73fd03f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffffef0ffcffcffbcfe0ffbff2cfc8ff233f8ffe
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 23087028457
noncomputable def c1307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbcfe3fc83f2cfcbff203f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1307t⟩
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  decide +kernel
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 1343028457
noncomputable def c1308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f70f1c0c40f100f40ccc33000c00c0c303030031
noncomputable def c1308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcf033f0cf0f3cc3e33fb3f2c3c83f23fcbcfe
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1308t⟩
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tl.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tr.values = true := by
  decide +kernel
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 2623028457
noncomputable def c1309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3cfcf3ccfecfc8ff2f3fb0fdc3c40fdc0c403030c0c0c03c43f2
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1309t⟩
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  decide +kernel
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 7743028457
noncomputable def c1310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c430cc300c4030c000c330300c0300f0c
noncomputable def c1310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cf0fe0c33c33f2300f4c0fd0c3c8f03e
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1310t⟩
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tl.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tr.values = true := by
  decide +kernel
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 9023028457
noncomputable def c1311tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3d303f40f31300c40331003c433f00ffc030f0000c330300f3c0300c
noncomputable def c1311tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c0fcf0cff83ffe0333c3f3e3c3f833f203ff40cf203fc8fcfe
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1311t⟩
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tl.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tr.values = true := by
  decide +kernel
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 14143028457
noncomputable def c1312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33cb03d03c70f103f4cccf330c0c00c0c30f033031
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3e33f8ff20fcb3f2ffcbcfe
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1312t⟩
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 16703028457
noncomputable def c1313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3ffcffccfecfc8ff2f3fb0fdc3c40fdc0c403030c0c0c03c43f2
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1313t⟩
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  decide +kernel
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 20543028457
noncomputable def c1314tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd30ff40ff1300c400f1303f433cc03f300ff0000c330300c0303fcc
noncomputable def c1314tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc3fff0fff8fffe0cffcf0fe0cff80ff233ff433f20ffc8f3fe
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1314t⟩
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tl.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tr.values = true := by
  decide +kernel
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 21823028457
noncomputable def c1315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fd03ff400f103fc4c0fd0cf303fcc000c330300c030c031
noncomputable def c1315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffc3ffe3fff833ff3c3f833fe0cfc80ff20ffc8f3fe
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1315t⟩
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tl.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tr.values = true := by
  decide +kernel
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 1282388457
noncomputable def c1316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fff2333f3f2c3f43f23fcb0f1c0c40f1303003030c300c00c40fd
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1316t⟩
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  decide +kernel
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 2562388457
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c703d03f703100c0c3030300f1
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333cff2f3c83f2cfcbff2
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 3845588457
noncomputable def c1318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc038ccf3fc83f2cfcbff203f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1318t⟩
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  decide +kernel
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 3848788457
noncomputable def c1319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00e333cff20fcb3f2ffc80fd03c70f100c403030c0c0cc0c70fd
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1319t⟩
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  decide +kernel
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 3864788457
noncomputable def c1320tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1f20abeb20002beafac801f2fabeaa217cbeafaa8000a0abeb2217c8000aa801f20abeaa0002800040c00000000600a8280001802b720002aa217c82afaa8
noncomputable def c1320tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf0bd5eacc1000f57cb304056800acc13c2e002b304003d5eacc10150000de5400055f279501500000a040000003281000157c8a0400055f5795
noncomputable def c1320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33485945544) c1320tll c1320tlr
noncomputable def c1320trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7802afbca01e0fabef280003eaf91e000a01bda8800282af9360000f93ce080003eaf3823c2e0055f94003d5f57e53c2f57d5f94ad8000050e
noncomputable def c1320trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3d5f583f3c2f57d60fc056800383f000f57ca0fcf0b801583f85e0fabd55807802af95e01e00abd55a17802af55601e0fabd5580783eaf95e
noncomputable def c1320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2299954988374) c1320trl c1320trr
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23219754981) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x157d400ad5f27d5e0abc0018000), (unpackWindows 7 3 5 0x785c07800ad0150001c0028000), c1320t⟩
theorem c1320tll_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tll.values = true := by
  decide +kernel
theorem c1320tlr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tlr.values = true := by
  decide +kernel
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33485945544) c1320tll c1320tlr (by decide +kernel) c1320tll_closed c1320tlr_closed
theorem c1320trl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320trl.values = true := by
  decide +kernel
theorem c1320trr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320trr.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2299954988374) c1320trl c1320trr (by decide +kernel) c1320trl_closed c1320trr_closed
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23219754981) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 3877588457
noncomputable def c1321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc0f8ccf3fc83f2cfcbff203f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1321t⟩
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  decide +kernel
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 3880788457
noncomputable def c1322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f40f1c3c40fd303303100c0c30f0c0c31
noncomputable def c1322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f3fe3ffbffeffcb03e0fcb3f23fc83fe
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1322t⟩
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tl.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tr.values = true := by
  decide +kernel
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 3893588457
noncomputable def c1323tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff1303f4c0310cf303fcc003c40ff03ffc0f0f0000c330303cfc0300c
noncomputable def c1323tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3fcffef0ff80ffe3c33c3ff2f00f83ffd0cff4cffd0cfcbc0fe
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c1323t⟩
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tl.values = true := by
  decide +kernel
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tr.values = true := by
  decide +kernel
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 3896788457
noncomputable def c1324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c0c00c0c303033031
noncomputable def c1324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f03e333cff2c3f43f2cfcbff2
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1324t⟩
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tl.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tr.values = true := by
  decide +kernel
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 5186388457
noncomputable def c1325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333fff2cfc8ff2000f0fdc3c40fdc0c403030c0c0c03c43f2
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1325t⟩
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  decide +kernel
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 5250388457
noncomputable def c1326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c403100c0c303033031
noncomputable def c1326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fff20fcb3f23fc8003
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1326t⟩
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tl.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tr.values = true := by
  decide +kernel
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 5314388457
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40fdc3f703100c0c3030300f1
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300f00f333fff20fcb3f23fc8003
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 5378388457
noncomputable def c1328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333fff2cfc8ff2000f0fdc3c40fdc0c403030c0c0c03c43f2
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1328t⟩
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  decide +kernel
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 5506388457
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf13033c0c00c303030c3031
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333cff2c3f43f2cfcbff2
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 5570388457
noncomputable def c1330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c403100c0c303033031
noncomputable def c1330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fff20fcb3f23fc8003
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1330t⟩
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tl.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tr.values = true := by
  decide +kernel
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 5698388457
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc80fdc3f43f2c0c40f100c0c3030330f1
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccff00c00f000f003300f00f
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 5826388457
noncomputable def c1332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333fff2cfc8ff200cf0fdc3c40fdc0c403030c0c0c03c43f2
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1332t⟩
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  decide +kernel
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 5954388457
noncomputable def c1333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c40fdc3f703100c0c3030300f1
noncomputable def c1333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cf00f333fff20fcb3f23fc8033
noncomputable def c1333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1333tl c1333tr
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1333t⟩
theorem c1333tl_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tl.values = true := by
  decide +kernel
theorem c1333tr_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tr.values = true := by
  decide +kernel
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1333tl c1333tr (by decide +kernel) c1333tl_closed c1333tr_closed
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 6018388457
noncomputable def c1334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c40fdc3f703100c0c3030300f1
noncomputable def c1334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333cc333fcbff200cfc33
noncomputable def c1334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1334tl c1334tr
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1334t⟩
theorem c1334tl_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tl.values = true := by
  decide +kernel
theorem c1334tr_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tr.values = true := by
  decide +kernel
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1334tl c1334tr (by decide +kernel) c1334tl_closed c1334tr_closed
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 6210388457
noncomputable def c1335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333fff2cfc8ff200cf0fdc3c40fdc0c403030c0c0c03c43f2
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1335t⟩
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  decide +kernel
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 6274388457
noncomputable def c1336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233c80fdc3f40f2c0c40f100c0c3030330f1
noncomputable def c1336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f303fc0fffc80330fcb3f23fcb033
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1336t⟩
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tl.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tr.values = true := by
  decide +kernel
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 6338388457
noncomputable def c1337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f33fc83f2cfcbff203f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033c00fc03cff30fcf3f3ffcf0cf
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1337t⟩
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tl.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tr.values = true := by
  decide +kernel
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 7682388457
noncomputable def c1338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cff2333c3f203f70fdcfc80f13c330310c3003030c0c0ccc330f1
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1338t⟩
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  decide +kernel
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 8971988457
noncomputable def c1339t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03cf0cf00c3800f20cfc80cce0ccf400f1000f4300c000c33030300c4c0fd
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1339t⟩
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339t.values = true := by
  decide +kernel
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 11586388457
noncomputable def c1340tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c33f0c3fc0c0cf0333303cc0c3000c30300cc0cf0
noncomputable def c1340tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333d03f7cf1cfc703d03c70f13f33031ccc4cf1
noncomputable def c1340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1340tll c1340tlr
noncomputable def c1340trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03ffc8003c00c3f2cfc8cf20ff73fdf3c8ff2
noncomputable def c1340trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf0c3f30fc03cc0ff03cf0f
noncomputable def c1340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1340trl c1340trr
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1340t⟩
theorem c1340tll_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tll.values = true := by
  decide +kernel
theorem c1340tlr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tlr.values = true := by
  decide +kernel
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1340tll c1340tlr (by decide +kernel) c1340tll_closed c1340tlr_closed
theorem c1340trl_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340trl.values = true := by
  decide +kernel
theorem c1340trr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340trr.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1340trl c1340trr (by decide +kernel) c1340trl_closed c1340trr_closed
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 11650388457
noncomputable def c1341tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1341tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc0f733d03f70f10cc733103c73f1
noncomputable def c1341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1341tll c1341tlr
noncomputable def c1341trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f003300c00fcfc8ff2cff4cf20fc8003
noncomputable def c1341trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0ff03c30fcc3ff0f
noncomputable def c1341tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c1341trl c1341trr
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1341t⟩
theorem c1341tll_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tll.values = true := by
  decide +kernel
theorem c1341tlr_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tlr.values = true := by
  decide +kernel
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1341tll c1341tlr (by decide +kernel) c1341tll_closed c1341tlr_closed
theorem c1341trl_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341trl.values = true := by
  decide +kernel
theorem c1341trr_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341trr.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c1341trl c1341trr (by decide +kernel) c1341trl_closed c1341trr_closed
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 11714388457
noncomputable def c1342tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11be0003dd246f0003376800280717aae1d00000e0b1be000038200103a5b72800000032810154000e254002800050c00000000600aa2800018001540000a050740000382
noncomputable def c1342tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8d8196c73de36065b1cd1be000cb6f015e000e91c08d8074e5bc6f80032dbc0000e96917de3600038cc00052d24033a0e000100f7c38000403df36000183c0028074b3f
noncomputable def c1342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3417720278490) c1342tl c1342tr
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe9600e800300018000), (unpackWindows 14 3 5 0x31be237cde36046f1bc23780155c3a10740008df0e741c0028000), c1342t⟩
theorem c1342tl_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tl.values = true := by
  decide +kernel
theorem c1342tr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tr.values = true := by
  decide +kernel
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3417720278490) c1342tl c1342tr (by decide +kernel) c1342tl_closed c1342tr_closed
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 11778388457
noncomputable def c1343tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3031ccc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1343tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83fdcff4cf2ccf40fdc3c73f1c0f70fd
noncomputable def c1343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1343tll c1343tlr
noncomputable def c1343trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f303c0c30f0c00f300c3033fc8003c00f303
noncomputable def c1343trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcffc3c0cf0c3f30f3c3cccf
noncomputable def c1343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c1343trl c1343trr
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1343t⟩
theorem c1343tll_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tll.values = true := by
  decide +kernel
theorem c1343tlr_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tlr.values = true := by
  decide +kernel
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1343tll c1343tlr (by decide +kernel) c1343tll_closed c1343tlr_closed
theorem c1343trl_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343trl.values = true := by
  decide +kernel
theorem c1343trr_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343trr.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c1343trl c1343trr (by decide +kernel) c1343trl_closed c1343trr_closed
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 11906388457
noncomputable def c1344tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf31330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c1344tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33c330f0fc3cfccf0000c33f20ffc8c3fd303f4ccfd33ff40c0f
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1344t⟩
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tl.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tr.values = true := by
  decide +kernel
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 11970388457
noncomputable def c1345tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf0cccc33f30cc3c03c30000c03030cc0c33c30
noncomputable def c1345tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1330c4c33133cc40031cffc0300c0f030c031
noncomputable def c1345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1345tll c1345tlr
noncomputable def c1345trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc030cfc83ff20000ccffd303f4ccfd30ff403f2
noncomputable def c1345trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf0f33cfccf3cf3c30cf00c3c330f0fc3cf0cf
noncomputable def c1345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3087) c1345trl c1345trr
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1345t⟩
theorem c1345tll_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tll.values = true := by
  decide +kernel
theorem c1345tlr_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tlr.values = true := by
  decide +kernel
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1345tll c1345tlr (by decide +kernel) c1345tll_closed c1345tlr_closed
theorem c1345trl_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345trl.values = true := by
  decide +kernel
theorem c1345trr_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345trr.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3087) c1345trl c1345trr (by decide +kernel) c1345trl_closed c1345trr_closed
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 12098388457
noncomputable def c1346tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c1346tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdccf40fdc3f73f1ccc40f1c3c703d
noncomputable def c1346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1346tll c1346tlr
noncomputable def c1346trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc00cc03003cff233c83f2cfc8003
noncomputable def c1346trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0ff03c30fcc3ff0f
noncomputable def c1346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c1346trl c1346trr
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1346t⟩
theorem c1346tll_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tll.values = true := by
  decide +kernel
theorem c1346tlr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tlr.values = true := by
  decide +kernel
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1346tll c1346tlr (by decide +kernel) c1346tll_closed c1346tlr_closed
theorem c1346trl_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346trl.values = true := by
  decide +kernel
theorem c1346trr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346trr.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c1346trl c1346trr (by decide +kernel) c1346trl_closed c1346trr_closed
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 12226388457
noncomputable def c1347tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c333300fcc33f300f0c33c30000c03030cc0c03330
noncomputable def c1347tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1330c4c33133cc43c0cccfc33ff00c030c031
noncomputable def c1347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c1347tll c1347tlr
noncomputable def c1347trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc33f20ffc8003330ff4cffd303f40cfd333f403f2
noncomputable def c1347trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf0f33cfccf3cf3c30cf00c3c330f0fc3cf0cf
noncomputable def c1347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3087) c1347trl c1347trr
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1347t⟩
theorem c1347tll_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tll.values = true := by
  decide +kernel
theorem c1347tlr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tlr.values = true := by
  decide +kernel
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c1347tll c1347tlr (by decide +kernel) c1347tll_closed c1347tlr_closed
theorem c1347trl_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347trl.values = true := by
  decide +kernel
theorem c1347trr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347trr.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3087) c1347trl c1347trr (by decide +kernel) c1347trl_closed c1347trr_closed
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 12354388457
noncomputable def c1348tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3bbe8000db200123a5b7292748000382eed20000e0800280717aa01540000a04000000328100000000600aa28000180000a00014300550003895
noncomputable def c1348tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x18b6120f6938000483df76000120c00052d24834efb6c5b78bbbedb16de24efa065b78bbbe8196de200136c5b788e938000483
noncomputable def c1348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1356807028178) c1348tll c1348tlr
noncomputable def c1348trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x37dde2d8edb4efa0032dbc09db2d8edbdf76cb63b6c09de2d8edb015e000e91f7dd800cedb00003a5a45c0005b16c27000a01d2cfc09d8074edb
noncomputable def c1348trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdf776c5b1dc09d8196c77df76065b1dc09ddb16c7700138b62dbd3bee2d8b6f0012cb62dbd3beb2d8b6feefacb62dbfbbee2d8b6f
noncomputable def c1348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4105586133871) c1348trl c1348trr
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3839029675535) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x62d865b16c5874b019600e800300018000), (unpackWindows 12 3 5 0xeefa9df77dd813b0155dda52748009da4e749c0028000), c1348t⟩
theorem c1348tll_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tll.values = true := by
  decide +kernel
theorem c1348tlr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tlr.values = true := by
  decide +kernel
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1356807028178) c1348tll c1348tlr (by decide +kernel) c1348tll_closed c1348tlr_closed
theorem c1348trl_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348trl.values = true := by
  decide +kernel
theorem c1348trr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348trr.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4105586133871) c1348trl c1348trr (by decide +kernel) c1348trl_closed c1348trr_closed
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3839029675535) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 12418388457
noncomputable def c1349tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3031ccc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1349tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf20fc83fdcff4cf2ccf40fdc3c73f1c0f70fd
noncomputable def c1349tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1349tll c1349tlr
noncomputable def c1349trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3003cf33fccfcf3c0ccc333fcbff200cfc33
noncomputable def c1349trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfcc3cf0f303fc0f0c3ff0f
noncomputable def c1349tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c1349trl c1349trr
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1349t⟩
theorem c1349tll_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tll.values = true := by
  decide +kernel
theorem c1349tlr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tlr.values = true := by
  decide +kernel
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1349tll c1349tlr (by decide +kernel) c1349tll_closed c1349tlr_closed
theorem c1349trl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349trl.values = true := by
  decide +kernel
theorem c1349trr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349trr.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c1349trl c1349trr (by decide +kernel) c1349trl_closed c1349trr_closed
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 12546388457
noncomputable def c1350tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff00c03330f0cf3c333f0cccc33f30000c33030cf0c000f0
noncomputable def c1350tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3d30cf400f100fc4c03d330c4c3310c3303ccc300c4cf31
noncomputable def c1350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c1350tll c1350tlr
noncomputable def c1350trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c03c33f20ffc8003333ff430f2303f4ccfd30ff43cf2
noncomputable def c1350trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3cff0f3c33cfccf0cc3cf30f0303c3c0f3f03c3f0f
noncomputable def c1350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c1350trl c1350trr
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1350t⟩
theorem c1350tll_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tll.values = true := by
  decide +kernel
theorem c1350tlr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tlr.values = true := by
  decide +kernel
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c1350tll c1350tlr (by decide +kernel) c1350tll_closed c1350tlr_closed
theorem c1350trl_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350trl.values = true := by
  decide +kernel
theorem c1350trr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350trr.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c1350trl c1350trr (by decide +kernel) c1350trl_closed c1350trr_closed
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 12610388457
noncomputable def c1351tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf31330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c1351tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33c330f0fc3cfccf000cc33f20ffc8c3fd303f4ccfd33ff40c0f
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1351t⟩
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tl.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tr.values = true := by
  decide +kernel
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 12674388457
noncomputable def c1352tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc330f0cf3c33330000c33030cf0c33f30
noncomputable def c1352tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f4cf31003c4cc310c0303c0c300c4c331
noncomputable def c1352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1352tll c1352tlr
noncomputable def c1352tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cfccf3cf3c3f0f0f03c330f3c33c300f000cc000f0cfc8c3fd33ff400f20ffc80c0f
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1352t⟩
theorem c1352tll_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tll.values = true := by
  decide +kernel
theorem c1352tlr_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tlr.values = true := by
  decide +kernel
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1352tll c1352tlr (by decide +kernel) c1352tll_closed c1352tlr_closed
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tr.values = true := by
  decide +kernel
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 12738388457
noncomputable def c1353tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c70313330fccccc4ff03030f3000c0c3033c0f0c
noncomputable def c1353tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0330fcb3f23fc83fdcff40fdc0f733dc3f4cf2
noncomputable def c1353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1353tll c1353tlr
noncomputable def c1353trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03cc0fcfccff3003f0f333ccf330ccf33303cc3f3
noncomputable def c1353trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33cf0f0c3f30ffc3cccf
noncomputable def c1353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c1353trl c1353trr
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1353t⟩
theorem c1353tll_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tll.values = true := by
  decide +kernel
theorem c1353tlr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tlr.values = true := by
  decide +kernel
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1353tll c1353tlr (by decide +kernel) c1353tll_closed c1353tlr_closed
theorem c1353trl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353trl.values = true := by
  decide +kernel
theorem c1353trr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353trr.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c1353trl c1353trr (by decide +kernel) c1353trl_closed c1353trr_closed
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 14082388457
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffffc8cffcfcb0fd0fc8ff2c3c703103c4c0c00c0c30f0300fd
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 15391188457
noncomputable def c1355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd33c7cf1f0f703103c4c0c00c0c30f0330f1
noncomputable def c1355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff33f3cfff3f333bccecfc8ff2ffc833f
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1355t⟩
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tl.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tr.values = true := by
  decide +kernel
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 16645588457
noncomputable def c1356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c4c0c00c303030c3c0c
noncomputable def c1356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffffcbc0e33ff3f203f70fd0fc8ff2
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1356t⟩
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tl.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tr.values = true := by
  decide +kernel
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 16648788457
noncomputable def c1357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff038cff3fc83f2cfcbff203f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1357t⟩
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  decide +kernel
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 16661588457
noncomputable def c1358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc0e33fcff20fcb3f2ffc80fd03c70f1f03003030c0c0cc0c70fd
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1358t⟩
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  decide +kernel
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 16680788457
noncomputable def c1359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f40f1c3c40fd303303100c0c30f0c3c31
noncomputable def c1359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3fe3ffbffeffcbc3e0fcb3f23fc83fe
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1359t⟩
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tl.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tr.values = true := by
  decide +kernel
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 16696788457
noncomputable def c1360tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4c031003c433cc000c330300c0303fcc
noncomputable def c1360tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff4cffd0fff4f3fd3c3f4c3fd0cff40ffd
noncomputable def c1360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1360tll c1360tlr
noncomputable def c1360trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcff833fe3cff8f0fe03fc83ff2fc0fbf0fe
noncomputable def c1360trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcf3ff0fffcf0ff0fff8fffeffff833ff
noncomputable def c1360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c1360trl c1360trr
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c1360t⟩
theorem c1360tll_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tll.values = true := by
  decide +kernel
theorem c1360tlr_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tlr.values = true := by
  decide +kernel
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1360tll c1360tlr (by decide +kernel) c1360tll_closed c1360tlr_closed
theorem c1360trl_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360trl.values = true := by
  decide +kernel
theorem c1360trr_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360trr.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c1360trl c1360trr (by decide +kernel) c1360trl_closed c1360trr_closed
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 16699988457
noncomputable def c1361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc80fdc3f43f2c0c40f100c0c3030330f1
noncomputable def c1361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe33ffcff0ffb3fef0f8cfef3f8ffe
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1361t⟩
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tl.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tr.values = true := by
  decide +kernel
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 16703188457
noncomputable def c1362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0f8cff3fc83f2cfcbff203f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1362t⟩
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  decide +kernel
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 17986388457
noncomputable def c1363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf13033c0c00c303030c3031
noncomputable def c1363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff00fc3f33fcff2c3f43f2cfcbff2
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1363t⟩
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  decide +kernel
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 18050388457
noncomputable def c1364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffff2cfc8ff2f00f0fdc3c40fdc0c403030c0c0c03c43f2
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1364t⟩
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  decide +kernel
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 18114388457
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c40fdc3f703100c0c3030300f1
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc03cfc8ff2ffcbc03
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 18178388457
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c40fdc3f703100c0c3030300f1
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ff0033fcbff2000fc03
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 18306388457
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c7c0c00c0c303033031
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffff20fcb3f23fcbc03
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 18498388457
noncomputable def c1368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703100c0c3030300f1
noncomputable def c1368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc03cfc8ff2ffc8c3f
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1368t⟩
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tl.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tr.values = true := by
  decide +kernel
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 18754388457
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703100c0c3030300f1
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffff20fcb3f23fcbc33
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 18818388457
noncomputable def c1370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffff2cfc8ff2f0cf0fdc3c40fdc0c403030c0c0c03c43f2
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1370t⟩
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  decide +kernel
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 18946388457
noncomputable def c1371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c703d3333ccc00c0c303033031
noncomputable def c1371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccffcfc8ff233cbcf20fcbff2
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1371t⟩
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  decide +kernel
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 19138388457
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffff2cfc8ff2f0cf0fdc3c40fdc0c403030c0c0c03c43f2
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 20482388457
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcff233fc3f203f70fdcfc80f13f330310f3003030c0c0ccf330f1
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 24386388457
noncomputable def c1374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf2c3f43fd00f40f1c3c40fdcf330cc0f30c0c00c0c300333031
noncomputable def c1374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ff30ff3c33f0cff20fcb3f20f0c0ff
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1374t⟩
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tl.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tr.values = true := by
  decide +kernel
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 24450388457
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd0fc80fdc3f43fdc0c40f100c0c3030330f1
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff3f0ccff3fc83c3cf0fcff
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 24578388457
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc80fdc3f43f2c0c40f100c0c3030330f1
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccffcf0cfc303ffcff
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part144
