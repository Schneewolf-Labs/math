import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1351M : Machine 4 := unpackMachine4 15179917217
noncomputable def c1351tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb88812fe6d017097bf95405c3defe550000fe5d8540005d892810000995d854055000991dc476f7bdfc311da5ef7f02e2af7bdfc0b8a812f7f00000000060311d80097c82e2a97bdfc00000003281
noncomputable def c1351tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2bdfcbe32e2204cb77cb88bdfcddf017097f2b1c00072ec483000a04caeac05c3dfcac72a8e000120c05c26578b20170fe5e2c8002caecc2601540000e08002800050e000bcbb30980004aec483
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 792620629613) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf7f1fcba6570264f7bd2f7812fe5d92bb00048000), (unpackWindows 5 3 5 0xb82e2202a80028000), c1351t⟩
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tl.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tr.values = true := by
  decide +kernel
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 792620629613) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 1099933537
noncomputable def c1352tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f00fcc3f0cfc3fc3ff000c03f0cfc0c3c
noncomputable def c1352tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cff0ffcfff30f1
noncomputable def c1352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1352tll c1352tlr
noncomputable def c1352trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e00cb0320038ffdc3f43fdcff7ffd
noncomputable def c1352trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cf38fceff3bcce033b0ce33383ce
noncomputable def c1352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1352trl c1352trr
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1352t⟩
theorem c1352tll_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tll.values = true := by
  decide +kernel
theorem c1352tlr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tlr.values = true := by
  decide +kernel
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1352tll c1352tlr (by decide +kernel) c1352tll_closed c1352tlr_closed
theorem c1352trl_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352trl.values = true := by
  decide +kernel
theorem c1352trr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352trr.values = true := by
  decide +kernel
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1352trl c1352trr (by decide +kernel) c1352trl_closed c1352trr_closed
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 1099973217
noncomputable def c1353tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x539498ceae55552633ab953ac00262740002633695015400262740552633ab90000000ca05ca701319d8aa9c04c676000281319a800000000600000466d1802a9c04c67600004da3281
noncomputable def c1353tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a8e000120dd63800048372aa04c5538aa7013154e2aaa04c553aaaa813154e53940025d1aaa70000b26015498cdcd8002c66d50e53ac0000e08002800050e729c0002c995550009746
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2633026319b40048000), (unpackWindows 12 3 5 0x53ad5555caa9555aa9ce538aa72aaa539402a80028000), c1353t⟩
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353tl.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353tr.values = true := by
  decide +kernel
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 1099981217
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccccef33b00e00cb03230380fd3fc7ff10fc403003c70f1cfc70fd
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 1099997217
noncomputable def c1355tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x759c0002c9a7670000b26b3ac0000e0ad3b26359b901540000e08002800050e016c98d66e4055000989db3ac002627400055a9281000000006000000003281000098d5a56ceb26359b9
noncomputable def c1355tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x759c04c6b6e7670131adb000a04c6aadd63800048300011ab520cb670131adb9da604c6d58b698131b5675a604c6d5ad3b0009746016c98d5cdaceb00097462d9c04c6d58aa38000483
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745200422) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x263502631ab40048000), (unpackWindows 12 3 5 0xb4ed675805b4ed375a65b4e7673ace2d9c02a80028000), c1355t⟩
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355tl.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355tr.values = true := by
  decide +kernel
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745200422) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 2507845337
noncomputable def c1356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33fc0ec0c8c0e30cf0f133c400c00c303003c7cf1
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1356t⟩
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  decide +kernel
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 2507845537
noncomputable def c1357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc403c00c00f0c3c00f1
noncomputable def c1357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cff338c33033cc0e00cb032c038cce
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1357t⟩
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  decide +kernel
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 3787893217
noncomputable def c1358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33fc0ec0c8c0e30cccf1f3c40f100c3030c3c400d
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1358t⟩
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  decide +kernel
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 3787973217
noncomputable def c1359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c00f0c3c30f1
noncomputable def c1359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cff338c33033cc0e00cb032c038cce
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1359t⟩
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tl.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tr.values = true := by
  decide +kernel
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 8907861217
noncomputable def c1360t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf300c8300ecc0cc030d000c03330003c40ccd
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1360t⟩
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360t.values = true := by
  decide +kernel
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 8907877217
noncomputable def c1361tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0ecc0cccf32330c8c3320c03800f1033343330000c00c300fcc0c032
noncomputable def c1361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf03c3cc0cf3333f33f3cffcf30f3ccccf3f33cf3cc030f
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1361t⟩
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tl.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tr.values = true := by
  decide +kernel
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 8907917217
noncomputable def c1362t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccc0cf00ccc0cf300fccc0320c03800f1000c03330033373033
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1362t⟩
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362t.values = true := by
  decide +kernel
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 8907941217
noncomputable def c1363tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccf7f0f10ccf4f33dfccc000f1000c033303ccc0f0f1
noncomputable def c1363tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033ff00ecc0ccc0cf300cbc0320f3f4fcfdff3f4300e
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1363t⟩
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 2) c1363tl.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 2) c1363tr.values = true := by
  decide +kernel
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 2) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 8907997217
noncomputable def c1364t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033f303300fcc0ff3033f4c032000c03330003c4300e
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1364t⟩
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364t.values = true := by
  decide +kernel
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 21707869217
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdcf34fcdffc73f13fc43cdc3c7ff003c73f000c03f03fc03f1
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30cc0ff3f383cecf3bfce33380cec33b00ec0c800e303bcce
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 21707877217
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc8fcdff343cd3fc7ff1cf343f103c70f13fc00300fc33f0ffc33f1
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffcc333f3bfce03fc3ce333bcce033800ec038c0ec33b3ce
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 21707909217
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa000143958b0000382000119b0e0b1652633ae1015498ceb855552633ae101540000e080003e23281b2b004c676000000032812ab004c67600000000180000137c460000281319a8aab004c67600002633615
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe98cdecd58b000989f000119be27f1638000483562c04c5538aa380004830154002627eaaa813154e015519bf118aaa813154e5554002711aaac0000b26b2b00002c98aac2633b3ec594002711acaa813154e
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752817422) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1319cdf1026319bc0048000), (unpackWindows 12 3 5 0xb2b15560aac2b16b2ab5554aaae2ca555402a80028000), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752817422) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 21707917217
noncomputable def c1368t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccc0ff03ccc0cf300fccc0320c03800f1000c033f003f373033
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1368t⟩
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368t.values = true := by
  decide +kernel
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 21707949217
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdcff4ffdffc73f13fc43fdc3c7ff003c73f000c03f03fc03f1
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30cc0ff3f383cecf3bfce33380cec33b00ec0c800e303bcce
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 21707973217
noncomputable def c1370tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x158b0000382000a00014395552633ae1000098cda554e52633ae101540000e0aaac01319d80000000ca0400281319a800000000600000466d18072b004c67600004da3281
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x154002627d58b000989faaaa04c5538aa38000483c58e000120d5550009c462a9c04c5538055263373672b00002c9aaac0000b2653940027119caa813154e
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744936718) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2633026319b40048000), (unpackWindows 11 3 5 0x15561cac2b16aaaae554aa72aaa539402a80028000), c1370t⟩
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tl.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744936718) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 21707981217
noncomputable def c1371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdcff4ffdffc73f13fc43fdc3c7ff003c73f000c03f03fc03f1
noncomputable def c1371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30cc0ff3f383cecf3bfce33380cec33b00ec0c800e303bcce
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1371t⟩
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  decide +kernel
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 21707997217
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff0c03b303303fcc0ffd000c033f0003c4c032
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 2) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 22987845217
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3303fcccec038c0ef3380323fc7ff10fc403003c70f1cfc7032
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 1292173297
noncomputable def c1374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f03230380f100c0cf003303cd
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1374t⟩
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  decide +kernel
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 2572173297
noncomputable def c1375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f03230c8c0e00c40f100c0cf003303cd
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1375t⟩
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  decide +kernel
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 3852173297
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf003330f000c00f033c30cc
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce003f00e3038cceff340320f373cd3f37032
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 7692173297
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f03230380f100c0cf003303cd
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 8972173297
noncomputable def c1378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f03230c8c0e00c40f100c0cf003303cd
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1378t⟩
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  decide +kernel
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 10252173297
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf003330f000c00f033c30cc
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce003f00e3038cceff340320f373cd3f37032
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 15372173297
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03ff0cb3cdc0c8c0ec3c4c3103c40cc00c0cf033303cd
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 16652173297
noncomputable def c1381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc0c8c3230380f100c0cf003303cd
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1381t⟩
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  decide +kernel
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 20492173297
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf003330f000c00f033c30cc
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce00ff00e3038cceff340320f373cd3f37032
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 21772173297
noncomputable def c1383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff03230380f100c0cf003303cd
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1383t⟩
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  decide +kernel
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 23052173297
noncomputable def c1384tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1384tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ff1ffc43cdc3c43f10f333cc03c73f1
noncomputable def c1384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1384tll c1384tlr
noncomputable def c1384trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303b3f2003b00e03cb0f2ff34032c0c83f2
noncomputable def c1384trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffce00fc0ff0f3b3cec338ccef338fce
noncomputable def c1384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1384trl c1384trr
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1384t⟩
theorem c1384tll_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tll.values = true := by
  decide +kernel
theorem c1384tlr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tlr.values = true := by
  decide +kernel
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1384tll c1384tlr (by decide +kernel) c1384tll_closed c1384tlr_closed
theorem c1384trl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384trl.values = true := by
  decide +kernel
theorem c1384trr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384trr.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1384trl c1384trr (by decide +kernel) c1384trl_closed c1384trr_closed
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 140173397
noncomputable def c1385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f03230380f100c0cf003303cd
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1385t⟩
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  decide +kernel
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 396173397
noncomputable def c1386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c38303cfcb332c3c8c0e0f343cc03c4ff000c0cf00333032
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1386t⟩
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  decide +kernel
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 460173397
noncomputable def c1387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3403103c40cc00c0cf03fc03cc
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0e3c3b0f230cb3323ccb3f2
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1387t⟩
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tl.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 524173397
noncomputable def c1388tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x700074540000000ca06f7500edac82dd403b6b2157500edac801547466b215750007ac8bdd4001eb200028007aa80000000060000022071802dd4001eb22ea90007ac8
noncomputable def c1388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbdee76d6ea4002a335ba9baae76d6ea4b7b9db5ba955ee76d6ea557b80f5ba9bdee03d6ea6eab80f5ba9000003d5c5405b80f5ba92dee03d6ea405b9db5ba9
noncomputable def c1388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68039297) c1388tll c1388tlr
noncomputable def c1388trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaa400024780551d1091e000a881d439575000091ebdd40002479529000038200007440e08055000038255d403d6f26f7500f5bc9baa40000e08002800050e
noncomputable def c1388trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2dd403a259800000e883b55ee03b555af7b80ed556016e746555957b8007556bdee001d55aeab8007556bdd4001e4d8aa900e8cc22dee001d558b7b80ed556
noncomputable def c1388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206461552290) c1388trl c1388trr
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787322198985) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x7464e8800ed01d0881c0038000), (unpackWindows 12 3 5 0xbdeeabdcb7bdd57016f754af752aea2dd402a80028000), c1388t⟩
theorem c1388tll_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tll.values = true := by
  decide +kernel
theorem c1388tlr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tlr.values = true := by
  decide +kernel
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68039297) c1388tll c1388tlr (by decide +kernel) c1388tll_closed c1388tlr_closed
theorem c1388trl_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388trl.values = true := by
  decide +kernel
theorem c1388trr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388trr.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206461552290) c1388trl c1388trr (by decide +kernel) c1388trl_closed c1388trr_closed
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787322198985) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 588173397
noncomputable def c1389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033c38003cfcb332c3c8c0e0f343cc03c4ff000c0cf00333032
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1389t⟩
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  decide +kernel
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 780173397
noncomputable def c1390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c40cc00c0cf0f3c30cc
noncomputable def c1390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3333cccc0e3f37fcdc0cbc0e
noncomputable def c1390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1390tl c1390tr
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1390t⟩
theorem c1390tl_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tl.values = true := by
  decide +kernel
theorem c1390tr_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tr.values = true := by
  decide +kernel
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1390tl c1390tr (by decide +kernel) c1390tl_closed c1390tr_closed
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 844173397
noncomputable def c1391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0ccf03233c8ff20f300f100c0cf003303cd
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1391t⟩
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  decide +kernel
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 1036173397
noncomputable def c1392tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500edae0bdd4001eb22ea90007ac8001c001d150b750007ac8000000006000001d11180000a001eaa15750007ac8
noncomputable def c1392tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb7500f5bc955ee03d6ea6f7b80f5ba9000a76d6ea6eab80f5ba90000888ca0400000f5715016e03d6ea4b7b80f5ba9
noncomputable def c1392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1392tll c1392tlr
noncomputable def c1392trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ea9000091e000a7445439575000091ebdd400024795290000382bdd403d6f240550000382baa40000e08002800050e
noncomputable def c1392trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3a22eef7b8007556016e03b5558b7b80075562dd4001e4d805500e8c46baae001d55957b8007556
noncomputable def c1392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733365696162) c1392trl c1392trr
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474516966345) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1d1101da03a00038000), (unpackWindows 12 3 5 0xbdeeabdcb7bdd57016f754af752aea2dd402a80028000), c1392t⟩
theorem c1392tll_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tll.values = true := by
  decide +kernel
theorem c1392tlr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tlr.values = true := by
  decide +kernel
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1392tll c1392tlr (by decide +kernel) c1392tll_closed c1392tlr_closed
theorem c1392trl_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392trl.values = true := by
  decide +kernel
theorem c1392trr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392trr.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733365696162) c1392trl c1392trr (by decide +kernel) c1392trl_closed c1392trr_closed
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474516966345) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 1164173397
noncomputable def c1393tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaa403b6b82ea90007ac8001c001d150aa900edae055d4001eb22f750007ac8000000006000002227180000a001eaa0aa90007ac8
noncomputable def c1393tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15476d6f2405500f5bc955d403d6f26f7500f5bc9baae03d6ea557b80f5ba90001138ca0400000f57152aae03d6ea6f7b80f5ba9
noncomputable def c1393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1393tll c1393tlr
noncomputable def c1393trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaa40002478002a22750e55d4000247af75000091e54a40000e080001d11382bdd476d6f240550000382baa40000e08002800050e
noncomputable def c1393trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3a22eef7b80075562aae03b555aeab80ed5562aae001d55aeab800755654b0001da8957500079362aa403a311957b8007556
noncomputable def c1393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22847494430) c1393trl c1393trr
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474547112905) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xe8880ed01d0889c0038000), (unpackWindows 11 3 5 0x17bdd57bdd572aaf7548aa95eea55d402a80028000), c1393t⟩
theorem c1393tll_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tll.values = true := by
  decide +kernel
theorem c1393tlr_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tlr.values = true := by
  decide +kernel
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1393tll c1393tlr (by decide +kernel) c1393tll_closed c1393tlr_closed
theorem c1393trl_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393trl.values = true := by
  decide +kernel
theorem c1393trr_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393trr.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22847494430) c1393trl c1393trr (by decide +kernel) c1393trl_closed c1393trr_closed
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474547112905) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 1228173397
noncomputable def c1394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc33303ccc0ec3cb3f23c3b03203c43cd033003033c0ff00f33332
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1394t⟩
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  decide +kernel
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 1292173497
noncomputable def c1395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c3f00f1c3c7cf000c303033c00fc
noncomputable def c1395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc0ef03bfcd0f373cd3f37032
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1395t⟩
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tl.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tr.values = true := by
  decide +kernel
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 2572173497
noncomputable def c1396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e303f0320f373cd30cb03103c40fc00c0cf0c3f30f1
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1396t⟩
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  decide +kernel
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 3852173497
noncomputable def c1397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f03230380f100c0cf003f03cd
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1397t⟩
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  decide +kernel
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 8972173497
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f3703230380f100c0cf003f000d
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 10252173497
noncomputable def c1399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf003f30f000c00f033c30fc
noncomputable def c1399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf338c0fc038c0e3338032c0c8fcd0f373cdff3400e
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1399t⟩
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tl.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tr.values = true := by
  decide +kernel
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 15372173497
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c40fc00c0cf0f3c30fc
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0c8c0e30fffcd0f373cd3f37032
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 16652173497
noncomputable def c1401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f133f3cfc03c40fc00c0cf0f3c30fc
noncomputable def c1401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc0e30ff032cf34fcdff37c32
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1401t⟩
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  decide +kernel
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 20492173497
noncomputable def c1402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff03230380f100c0cf003f03cd
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1402t⟩
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  decide +kernel
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 23052173497
noncomputable def c1403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f103c70f1cfc7cf003f30f000c00f033c30fc
noncomputable def c1403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cce30ff0ce30380ce333b032003bfcdcf34fcd00cb00e
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1403t⟩
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  decide +kernel
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 396173597
noncomputable def c1404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33038f0ec3cb032cccb3f203c40fc0ff0cf000c03303fc03cd
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1404t⟩
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  decide +kernel
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 460173597
noncomputable def c1405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383c3c0c8cf23fc833103c40fc00c0cf00ff03cd
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1405t⟩
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  decide +kernel
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 524173597
noncomputable def c1406tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x700074d4bdd4001eb215260007ac8015474e6b20b750007ac8000000006000002607180000a001eaa25750007ac8
noncomputable def c1406tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ea900f5bb195ee03d6ea6f7b80f5ba9000a9cd6ea552b80f5ba90001038ca0400000f5715016e03d6ea4b7b80f5ba9
noncomputable def c1406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1406tll c1406tlr
noncomputable def c1406trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x551d3091e95d4000247af75000091e54980002478002800050ebaa40000e0a4c90000382000074c0e08002a60750e
noncomputable def c1406trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3a60ec05b9d395562dd403a659a57b80075562aa403a730952b80075562dee001d55af7b8007556
noncomputable def c1406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206461552166) c1406trl c1406trr
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xe9c9d3001d2981c0038000), (unpackWindows 13 3 5 0x5ef795ee5bdd52b80b7baa4a932f754aea2dd402a80028000), c1406t⟩
theorem c1406tll_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tll.values = true := by
  decide +kernel
theorem c1406tlr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tlr.values = true := by
  decide +kernel
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1406tll c1406tlr (by decide +kernel) c1406tll_closed c1406tlr_closed
theorem c1406trl_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406trl.values = true := by
  decide +kernel
theorem c1406trr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406trr.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206461552166) c1406trl c1406trr (by decide +kernel) c1406trl_closed c1406trr_closed
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 588173597
noncomputable def c1407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0030c0cc0ec3cb3f23c3b03203c43cd03f003033c0ff00ff3332
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1407t⟩
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  decide +kernel
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 1036173597
noncomputable def c1408tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x562e03d6ea4aac00f5bb1bdee03d6ea40002623281000003d5c5717b80f5ba9001c001d3531750007ac85618001eb200028007aa8000000006000001d31180bdd4001eb200000003281
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x158b8007556000003a62eef7b80075562ab0001d89805500e9c46c5ee001d55af75000091ec5d40002478002800050ebaa40000e0b0c90000382000a74c5439586000091e
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3a6203a40038000), (unpackWindows 10 3 5 0xaac2b17c5ef7bdd58662eabdd402a80028000), c1408t⟩
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408tl.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 1164173597
noncomputable def c1409tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550000382962e03d6ea552c00f5bb1bdee03d6ea400044e3281000003d5c5717b80f5ba9001c001d3531750007ac89618001eb200028007aa8000000006000002627180bdd4001eb200000003281
noncomputable def c1409tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x962e001d55800000e98bbbdee001d55952c00076262aa403a711b17b80075569618000247af75000091ec5d40002478002800050ec3240000e080001d31382000a989d4380551d3191e
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206461522818) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1d3101d2989c0038000), (unpackWindows 11 3 5 0xa96258be2f7bdee554a58662eabdd402a80028000), c1409t⟩
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409tl.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409tr.values = true := by
  decide +kernel
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206461522818) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 1228173597
noncomputable def c1410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f3703230383fc00c0cf003f00f1
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1410t⟩
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  decide +kernel
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 1292181297
noncomputable def c1411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303800f0f3703230c80f100340cc00c0cf000c40cd
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1411t⟩
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  decide +kernel
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 14092181297
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e00ff03203343cd30c803103c4cf000c0c30033000d
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 76181397
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x337ff100373f1c3c43f13fc403103330cc33c003003c30f0f3c00f1
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03cc0cf03f338c0e333830330c8032c0c8fcd0f373cdff3700e
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 140181397
noncomputable def c1414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383030f3703230c80f100340cc00c0cf000c40cd
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1414t⟩
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  decide +kernel
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 204181397
noncomputable def c1415tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1415tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf3400d03370cdcfc4ff103c70f10fc7ff1
noncomputable def c1415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1415tll c1415tlr
noncomputable def c1415trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e30383f2cfc800e30c80f2ff34032c0cb0f2
noncomputable def c1415trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0ffce0c0f3030f3b3cec338ccef338fce
noncomputable def c1415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1415trl c1415trr
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1415t⟩
theorem c1415tll_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tll.values = true := by
  decide +kernel
theorem c1415tlr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tlr.values = true := by
  decide +kernel
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1415tll c1415tlr (by decide +kernel) c1415tll_closed c1415tlr_closed
theorem c1415trl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415trl.values = true := by
  decide +kernel
theorem c1415trr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415trr.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1415trl c1415trr (by decide +kernel) c1415trl_closed c1415trr_closed
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 396181397
noncomputable def c1416tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f0f03c000f03f0c3fc30c03c3cc300f0c30c30000c00c30330c33c30
noncomputable def c1416tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0c0fc0fcf00f3c33cf0ff3c30cf0333c3f0f0cc3c0f0f0033c3ccf0
noncomputable def c1416tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12528) c1416tllll c1416tlllr
noncomputable def c1416tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccc333000cc0ffc33ff0c03330ff033fc333f0f0fc033f003fc3cff0
noncomputable def c1416tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc400f100cc7033103cc70031030c70fccc0f300fcc000c70c31
noncomputable def c1416tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c1416tllrl c1416tllrr
noncomputable def c1416tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c1416tlll c1416tllr
noncomputable def c1416tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f1ccfc4c3f100fc703f1f0fc4f0f1fc3c430f1303c7c0f1cc3c40cf1
noncomputable def c1416tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0034c00d3ffc7fff100037cff10ffc70ff1fcfc40ff133fc73ff1
noncomputable def c1416tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1416tlrll c1416tlrlr
noncomputable def c1416tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0cd0c33700cdc3c3400cd30334030dc0c34cc0d030370c0df30340f0d
noncomputable def c1416tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3733cdc0f34c3cdf0f34cccdf33340ccd3c337f0cdc333403cd
noncomputable def c1416tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1416tlrrl c1416tlrrr
noncomputable def c1416tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c1416tlrl c1416tlrr
noncomputable def c1416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1416tll c1416tlr
noncomputable def c1416trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c32330c83032300cbc032030cbcfcd000cb0fcdfcf340fcd33f370032
noncomputable def c1416trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc800f2c3cc8cf32f3ccbc3320cccb03320f0c8033230cc80f32
noncomputable def c1416trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248882) c1416trlll c1416trllr
noncomputable def c1416trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff233fc833f2c0fc8c3f203fc8ccf20f3c80cf2303c830f2c33c803f2
noncomputable def c1416trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3303bcc0efc0380c0ec3038300ecc038c00e0003b000ef0038f00e
noncomputable def c1416trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1416trlrl c1416trlrr
noncomputable def c1416trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1416trll c1416trlr
noncomputable def c1416trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf0e0fc3b0f0e0cc380f0e33c3b030e30c3bfc0ecf038fc0e00c3bc30e
noncomputable def c1416trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33383cce0333b0cce3333b30ce3c33bc0cec0338c0ce0c33bf0ce
noncomputable def c1416trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1416trrll c1416trrlr
noncomputable def c1416trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fce33f3bf3ceccf38f3ce03f38c3cef0f3803ce3f33bfccec0f3833ce
noncomputable def c1416trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0fcf03f0c0c0f03c3c0c0303c0c0cffce0ff3b3fcefff38c303
noncomputable def c1416trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249806) c1416trrrl c1416trrrr
noncomputable def c1416trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c1416trrl c1416trrr
noncomputable def c1416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1416trl c1416trr
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1416t⟩
theorem c1416tllll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tllll.values = true := by
  decide +kernel
theorem c1416tlllr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlllr.values = true := by
  decide +kernel
theorem c1416tlll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12528) c1416tllll c1416tlllr (by decide +kernel) c1416tllll_closed c1416tlllr_closed
theorem c1416tllrl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tllrl.values = true := by
  decide +kernel
theorem c1416tllrr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tllrr.values = true := by
  decide +kernel
theorem c1416tllr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c1416tllrl c1416tllrr (by decide +kernel) c1416tllrl_closed c1416tllrr_closed
theorem c1416tll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c1416tlll c1416tllr (by decide +kernel) c1416tlll_closed c1416tllr_closed
theorem c1416tlrll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlrll.values = true := by
  decide +kernel
theorem c1416tlrlr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlrlr.values = true := by
  decide +kernel
theorem c1416tlrl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1416tlrll c1416tlrlr (by decide +kernel) c1416tlrll_closed c1416tlrlr_closed
theorem c1416tlrrl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlrrl.values = true := by
  decide +kernel
theorem c1416tlrrr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlrrr.values = true := by
  decide +kernel
theorem c1416tlrr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1416tlrrl c1416tlrrr (by decide +kernel) c1416tlrrl_closed c1416tlrrr_closed
theorem c1416tlr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c1416tlrl c1416tlrr (by decide +kernel) c1416tlrl_closed c1416tlrr_closed
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1416tll c1416tlr (by decide +kernel) c1416tll_closed c1416tlr_closed
theorem c1416trlll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trlll.values = true := by
  decide +kernel
theorem c1416trllr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trllr.values = true := by
  decide +kernel
theorem c1416trll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248882) c1416trlll c1416trllr (by decide +kernel) c1416trlll_closed c1416trllr_closed
theorem c1416trlrl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trlrl.values = true := by
  decide +kernel
theorem c1416trlrr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trlrr.values = true := by
  decide +kernel
theorem c1416trlr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1416trlrl c1416trlrr (by decide +kernel) c1416trlrl_closed c1416trlrr_closed
theorem c1416trl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1416trll c1416trlr (by decide +kernel) c1416trll_closed c1416trlr_closed
theorem c1416trrll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trrll.values = true := by
  decide +kernel
theorem c1416trrlr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trrlr.values = true := by
  decide +kernel
theorem c1416trrl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1416trrll c1416trrlr (by decide +kernel) c1416trrll_closed c1416trrlr_closed
theorem c1416trrrl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trrrl.values = true := by
  decide +kernel
theorem c1416trrrr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trrrr.values = true := by
  decide +kernel
theorem c1416trrr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249806) c1416trrrl c1416trrrr (by decide +kernel) c1416trrrl_closed c1416trrrr_closed
theorem c1416trr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c1416trrl c1416trrr (by decide +kernel) c1416trrl_closed c1416trrr_closed
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1416trl c1416trr (by decide +kernel) c1416trl_closed c1416trr_closed
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 460181397
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xd00c340c31003c40cf1003300ccc000c030f00cfc00031
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330e00c0cc0f2333c8300e300c830320333403cd03f343332
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 524181397
noncomputable def c1418tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x408600000140400000000c5017df2801cd75a057ca00735d6829f2801cd75a0014a1ce85d687df28000775a057ca0001dd6829f28000775a000050001dd280000000000c0102180001ce1400000e5954d01f29a0001dd68
noncomputable def c1418tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1f7df1cd75f2900014e85d7ca457df1cd75f290057c735d7ca5f29f1cd75f2929f7c735d7ca457df00775f2929f7c01dd7ca4015f00775f290000001dd405404080000181d7ca7c01dd7ca5f7df00775f29
noncomputable def c1418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1498727681) c1418tll c1418tlr
noncomputable def c1418trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x101ce595227df28000768d9f7ca00001a1e0001400002838a7ca00001a1e7ca6800006878014a000007027ca6800001c0800100001c87529f2801dd7da5f7ca00775f692181400001c08a69a00000702
noncomputable def c1418trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x57ca00739a860102001ce598df7df00734a7615f7c01cd29d8a7df00734a760057c73a129d857df0001ca7629f7c000729d8529a0073a15a00014e5952938014a1ce59a567ca7c000729d9f7df0001ca76
noncomputable def c1418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 548218215714106) c1418trl c1418trr
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 96525102833513) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x73a11ce58e5950073801cd0001c0000), (unpackWindows 15 3 6 0x1f7df29f7c57df7ca7c015f7ca69021800041f7ca29f2857ca005280408000140000), c1418t⟩
theorem c1418tll_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tll.values = true := by
  decide +kernel
theorem c1418tlr_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tlr.values = true := by
  decide +kernel
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1498727681) c1418tll c1418tlr (by decide +kernel) c1418tll_closed c1418tlr_closed
theorem c1418trl_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418trl.values = true := by
  decide +kernel
theorem c1418trr_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418trr.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 548218215714106) c1418trl c1418trr (by decide +kernel) c1418trl_closed c1418trr_closed
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 96525102833513) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 588181397
noncomputable def c1419tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15428000382000003de0541050000a1d0020001d5760aa0000281000000006020aa0007714000a001eec00000003281
noncomputable def c1419tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x41403ba54c0081dd292b0000e94a50c0004a48403000a000183800021084030001242100c0004a52403
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085450114) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4a5274a477480774a48921084200038000), (unpackWindows 5 3 5 0x4154002008280028000), c1419t⟩
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tl.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tr.values = true := by
  decide +kernel
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085450114) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 716181397
noncomputable def c1420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383330f3703230c80f100340cc00c0cf000c40cd
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1420t⟩
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  decide +kernel
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 780181397
noncomputable def c1421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x340cdc3c4cf1f3c70cc00c7cf000c0cf003300f1
noncomputable def c1421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff33f038333cccf03230c8fcd0f373cdff34c0e
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1421t⟩
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tl.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tr.values = true := by
  decide +kernel
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 844181397
noncomputable def c1422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333fc8c0e30c83cdc0c8cf2003403103c40cc00c0cf00f300cd
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1422t⟩
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  decide +kernel
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
