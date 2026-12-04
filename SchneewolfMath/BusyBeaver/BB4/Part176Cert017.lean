import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c1359M : Machine 4 := unpackMachine4 424701437
noncomputable def c1359tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16ac767320002e732ac4016b963b32005a8019cc8000ac74ab100028332ac400000000600ab28008a9c596a0003280002bb32ac4
noncomputable def c1359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x672c7150000eb38a04055832c7150000ecb1c540000003281016aece732005ae739cc801560000a04000658e281
noncomputable def c1359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24296791240) c1359tll c1359tlr
noncomputable def c1359trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2832c8ba000b9ce5954ab28000382000a00016380028339655000b963acb4ab28019655000ac765954002bb39655
noncomputable def c1359trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x58e58e95b01620ce64cc058bb3993301639ce64cc0588019933000b9cb22e8002b1d68ba594e000100c058b1d9933
noncomputable def c1359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733137082) c1359trl c1359trr
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52258581) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19ce5d9c833963b200658eb658ece58ecb01960000), (unpackWindows 4 3 5 0x15655940028000), c1359t⟩
theorem c1359tll_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tll.values = true := by
  decide +kernel
theorem c1359tlr_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tlr.values = true := by
  decide +kernel
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24296791240) c1359tll c1359tlr (by decide +kernel) c1359tll_closed c1359tlr_closed
theorem c1359trl_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359trl.values = true := by
  decide +kernel
theorem c1359trr_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359trr.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733137082) c1359trl c1359trr (by decide +kernel) c1359trl_closed c1359trr_closed
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52258581) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 424709437
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7c3c00c3c3030f3c31
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cf3efcfbc3ef337c3230f833e
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 424773437
noncomputable def c1361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fc3230f8cfdf0c40f1f3f4ffcf3f03fcf0f0030f0c0c3c33f3ffc
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1361t⟩
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  decide +kernel
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 424781437
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c43f1f0f7c3c00c3c3030f3c31
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccfe3ffbc320ff4ffdfff4c3e
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 424789437
noncomputable def c1363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc030ffbc3230f8ffe33f7c3103c4c3c00c3c30f0f3cfd
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1363t⟩
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  decide +kernel
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 424653537
noncomputable def c1364tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f0ff0ffc3cf000c303033c03f0
noncomputable def c1364tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccff0cfcf0f00fcc3f3cfc
noncomputable def c1364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1364tll c1364tlr
noncomputable def c1364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00ccfe3ff8c3eff37c32f0f83cdf037ccdf3c7c3103c4cf10fc4fcd
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1364t⟩
theorem c1364tll_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tll.values = true := by
  decide +kernel
theorem c1364tlr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tlr.values = true := by
  decide +kernel
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1364tll c1364tlr (by decide +kernel) c1364tll_closed c1364tlr_closed
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tr.values = true := by
  decide +kernel
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 424661537
noncomputable def c1365tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c03f30fc3fc3ff000c03f0cfc0c3c
noncomputable def c1365tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7c3103c70f1fff00310ff33fc3ff3031
noncomputable def c1365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1365tll c1365tlr
noncomputable def c1365trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf370cdf3343cdc037c0d3fc7ff100340cd
noncomputable def c1365trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f3f8ffefff8c3eff34c32f0c8cfe
noncomputable def c1365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1365trl c1365trr
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1365t⟩
theorem c1365tll_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tll.values = true := by
  decide +kernel
theorem c1365tlr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tlr.values = true := by
  decide +kernel
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1365tll c1365tlr (by decide +kernel) c1365tll_closed c1365tlr_closed
theorem c1365trl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365trl.values = true := by
  decide +kernel
theorem c1365trr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365trr.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1365trl c1365trr (by decide +kernel) c1365trl_closed c1365trr_closed
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 424669537
noncomputable def c1366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f0c3c3fc3ff000f3cf00fc30f000c00f033c33f0
noncomputable def c1366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1fff0c31f0c43fccff0cfc03f30fcf3f0ffc
noncomputable def c1366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1366tll c1366tlr
noncomputable def c1366trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff370320f373cd3f37c0d3337ff1cfc4ff13037ccd
noncomputable def c1366trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03cff8ffefff8cfef3f80fec0f8c3ec3f83fe
noncomputable def c1366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1366trl c1366trr
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1366t⟩
theorem c1366tll_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tll.values = true := by
  decide +kernel
theorem c1366tlr_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tlr.values = true := by
  decide +kernel
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1366tll c1366tlr (by decide +kernel) c1366tll_closed c1366tlr_closed
theorem c1366trl_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366trl.values = true := by
  decide +kernel
theorem c1366trr_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366trr.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1366trl c1366trr (by decide +kernel) c1366trl_closed c1366trr_closed
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 424693537
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3fc0cff0f3fc033f0f0fcfc3f003fc0fcf3f03c0ccf00ff0000c003f03c0f030fc
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0030cff83ffefc0c8f3cd3ff34303e3c33400f103fc7fffc0fff0fffc3c0c4fccd
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 424701537
noncomputable def c1368tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa8bbf2b00005df97942aca0022e7005581177940000000060000052ef1800000fcbc6000003297794
noncomputable def c1368tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1966a05400033502810001766a0540005de3281000b9652f3005580002810000000ca0400065e3281
noncomputable def c1368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769215436) c1368tll c1368tlr
noncomputable def c1368tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x166fcb29ac059a2eca6b01674bb29ac002e59a9c2000afcbd638002dd9a9c2594e000100c002a2ef58e2aca0000e08002800058e0156ca5d8f4002d2ecd2d000afcb34b4055811763d015777e58f4002d2ef58e
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 707710253) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1966aecd5df9652e045f2ca5d947e5f4bbd177bf2ca5d88bb00040000), (unpackWindows 4 3 5 0x15655940028000), c1368t⟩
theorem c1368tll_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tll.values = true := by
  decide +kernel
theorem c1368tlr_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tlr.values = true := by
  decide +kernel
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769215436) c1368tll c1368tlr (by decide +kernel) c1368tll_closed c1368tlr_closed
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tr.values = true := by
  decide +kernel
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 707710253) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 424709537
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f1f0c4ffcfff00f1f3f00fc33f0c3c00c03f0f0f03fc
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef00fcfefcf8cfe3ff8c3ef0fbfcdf037ccdf0c8f3e
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 424733537
noncomputable def c1370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef00fc3230f8cfe33f7cfd03c43f1f0f7ffd
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1370t⟩
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tl.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 424741537
noncomputable def c1371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c1371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc3e33f8ffef3f7ffd03c43f1f0f7c32
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1371t⟩
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  decide +kernel
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 424749537
noncomputable def c1372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c40f10ff0ffcfff00fc33f0c3c00c03f0f0f3cfc
noncomputable def c1372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef00ccfef3f8ffef0c8c3ef0f7cfdfff7c3e
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1372t⟩
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  decide +kernel
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 424773537
noncomputable def c1373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c1373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc3e33f8ffef3f7ffd03c43f1f0f7c32
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1373t⟩
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tl.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tr.values = true := by
  decide +kernel
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 424781537
noncomputable def c1374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c40f10ff0ffcfff00fc33f0c3c00c03f0f0f3cfc
noncomputable def c1374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef00fc3230f8cfe0ff4ffdf0f4cfdf3f7ffd
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1374t⟩
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tl.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tr.values = true := by
  decide +kernel
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 424789537
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf0c7cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef00ccfef3f8ffefff7c320fc7c3df3f4c3e
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 424693557
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c40cf1003c4f031fc0c4f0f13ccf0033c0ccf0f03c000c00330fc0f3f33c
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccfbf003fc0fbf0320c0f8333e3f3340ccd0f334f0cdff3c430cdfc337fccd
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 2) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 2) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 2) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 424709557
noncomputable def c1377tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33430f13c3c7f0f13c0c7f031000c0f03cfc0f000f1
noncomputable def c1377tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc00c333e3ccfbf33e3c0fbf03efc337f0320c0f8033e
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1377t⟩
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377tl.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377tr.values = true := by
  decide +kernel
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 424773557
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13ff3ffcf0c4cfcf3f0c3c00c03f0f0f03fc
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef00fc3230f8cfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 424781557
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0fc7c3d03f7c3100c0c3cf0f00f1
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccfe3ffbc320ff4ffdfff4c3e
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 424789557
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0033cffbf3fe00ffbf0320c0f833fe3c3f400f10c3f7f03c000c0f03c3c0c7f0fd
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 424653577
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7c3c00c303030f3c31
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccfef3fbc3ef037c3230f80fe
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 424661577
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f1c3c703100c0c3cf0f3c31
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccfef3f80fe30cbc3230fb0fe
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 424701577
noncomputable def c1383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00ccfef3f8c3e30cbc3203f8c0d03c400d00c403030f3c3cf0c7c0d
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1383t⟩
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  decide +kernel
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 424709577
noncomputable def c1384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00ccfef3fbc3e00f8c3e03fbc0d03c4c0d30c403030f3c3cf0c7c32
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1384t⟩
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  decide +kernel
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 424733577
noncomputable def c1385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00ccfef3f8c3ef3f7c3203fbc3d03c4c3df0f0030f0c0c3cf0c4cfd
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1385t⟩
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  decide +kernel
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 424741577
noncomputable def c1386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef00c0fef0c8c3e33f80f130f7c3c00c0c3cf0c7c3d
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1386t⟩
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  decide +kernel
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 424749577
noncomputable def c1387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef00c0fef0c8c3e33f80f130f7c3c00c0c3cf0c7c3d
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1387t⟩
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  decide +kernel
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 424757577
noncomputable def c1388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef00c0fef0c8c3e33f80f130f7c3c00c0c3cf0c7c3d
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1388t⟩
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  decide +kernel
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 424781577
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fdf0c40f100c0c3cf0f03f1
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00ccfef3f8ffef0c8c3e0ff4ffdfff40fe
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 424789577
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef00c0fef0c8c3e33f80f130f7c3c00c0c3cf0c7c3d
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 1704645597
noncomputable def c1391tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0033c30cf3c33cf00f0f03c000c00330300f3f03c
noncomputable def c1391tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf1fc3c40cf13f3c400f1fccf0f031fc0c4f0f1
noncomputable def c1391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c1391tll c1391tlr
noncomputable def c1391trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc30c30cf0c3fc30ff33e0c0fbf03e0ccfbf003
noncomputable def c1391trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccf0333c3ccf3f33cf0cf3f30ffcc30c33ff0cf
noncomputable def c1391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c1391trl c1391trr
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1391t⟩
theorem c1391tll_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tll.values = true := by
  decide +kernel
theorem c1391tlr_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tlr.values = true := by
  decide +kernel
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c1391tll c1391tlr (by decide +kernel) c1391tll_closed c1391tlr_closed
theorem c1391trl_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391trl.values = true := by
  decide +kernel
theorem c1391trr_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391trr.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c1391trl c1391trr (by decide +kernel) c1391trl_closed c1391trr_closed
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 4264645597
noncomputable def c1392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0cf333fc03c0f8c3e033fc3203c70f130c403030f3c3cf0c403e
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1392t⟩
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  decide +kernel
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 5544645597
noncomputable def c1393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb0f133c7cf1f0f3c3100c303030f00f1
noncomputable def c1393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333c00ff0f8003f00f00f
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1393t⟩
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tl.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tr.values = true := by
  decide +kernel
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 8104645597
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32fcc80f1f0c7f31f3c433c3cf0c3c00c0330f0f3f3c
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0ff30fc0f033fc03fc0cf3e30fbc3efcf80c3
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 10664645597
noncomputable def c1395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32f0c833233c7f3103c7cf1fcf033c3cf0c3c00c0330f0f3c31
noncomputable def c1395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccff03ccc3f30ff0ffc0ff3ef00c33e30fbc3e3cf80c3
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1395t⟩
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tl.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tr.values = true := by
  decide +kernel
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 11944645597
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e30fbc3efccbcf1f0cbcf2fcc7f3cf0c7c3c00c0c3c3cf00f1
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3c30f3c3c0cf303fcc3003c303000fc03fc0fc0f
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 14504645597
noncomputable def c1397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc3ef00c0fff0c40f100c0c3cf0f3c32
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1397t⟩
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  decide +kernel
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 17064645597
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc0303fc0f1f0cbc3c00c0c3cf0c4c3e
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 18344645597
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff00cc3f03fc0f1f0cbc3c00c0c3cf0c4c3e
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 488693237
noncomputable def c1400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0330fbc3ef037cf13037c3203c7c0cf0c400c00c30303030cf1
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1400t⟩
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  decide +kernel
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 488693257
noncomputable def c1401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fc3230fbc0dc3c4c0d30cbc3100c70313030030003300cf0300f1
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1401t⟩
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  decide +kernel
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 488693297
noncomputable def c1402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00c003c00fc32f034c3230f80f130c7c31f0300300030c0c00c4c0d
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1402t⟩
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  decide +kernel
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 488693337
noncomputable def c1403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef00cc0df037c32f033c3100c000c30300f1
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1403t⟩
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  decide +kernel
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 488693357
noncomputable def c1404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc0330c8c0df037c3203c4031f0c4c0c00c000cf03000d
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1404t⟩
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  decide +kernel
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 488693377
noncomputable def c1405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x37c3103c7c0c00c000c3030c31
noncomputable def c1405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc3e300c03ef034032f0c8c3e
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1405t⟩
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tl.values = true := by
  decide +kernel
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tr.values = true := by
  decide +kernel
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 488693437
noncomputable def c1406tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff00cfc0f3f0fcfc030f03c3c3f030000c0f03003cc3f0f0
noncomputable def c1406tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3cffcf3f33c03cf03f3c00cf0333c0c0f0f03cfc0f0f33c
noncomputable def c1406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1406tll c1406tlr
noncomputable def c1406trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf34f3cd3c337f0cd00f34f00dfc034f3f1003c40cf13ffc430cd
noncomputable def c1406trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffefc00c3f3efc3fbf3fefff37f03203f343fcd3ff34303e
noncomputable def c1406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c1406trl c1406trr
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1406t⟩
theorem c1406tll_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tll.values = true := by
  decide +kernel
theorem c1406tlr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tlr.values = true := by
  decide +kernel
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1406tll c1406tlr (by decide +kernel) c1406tll_closed c1406tlr_closed
theorem c1406trl_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406trl.values = true := by
  decide +kernel
theorem c1406trr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406trr.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c1406trl c1406trr (by decide +kernel) c1406trl_closed c1406trr_closed
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 488693457
noncomputable def c1407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc033037c0df0c8c31f0c4c3c00c003cf0f00f1
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1407t⟩
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  decide +kernel
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 488693477
noncomputable def c1408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc03f034c32f0cbc3103c4c3c00c003cf0f0c0d
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1408t⟩
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  decide +kernel
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 488693497
noncomputable def c1409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00fc323037c0d30fbc3103c4c3c00c003cf0f000d
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1409t⟩
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  decide +kernel
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 488693537
noncomputable def c1410tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f03c0ccf0303c000c003f003fc0f03c
noncomputable def c1410tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcff033fc3cff00cfc0c3f0f0fcfc3f003fc
noncomputable def c1410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1410tll c1410tlr
noncomputable def c1410trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0340ff13c034f0310fff0fffcffff000f1
noncomputable def c1410trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00c33fe0fffbf0323f334f3cd3ff34303e
noncomputable def c1410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1410trl c1410trr
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c1410t⟩
theorem c1410tll_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410tll.values = true := by
  decide +kernel
theorem c1410tlr_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410tlr.values = true := by
  decide +kernel
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1410tll c1410tlr (by decide +kernel) c1410tll_closed c1410tlr_closed
theorem c1410trl_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410trl.values = true := by
  decide +kernel
theorem c1410trr_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410trr.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1410trl c1410trr (by decide +kernel) c1410trl_closed c1410trr_closed
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 488693557
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c7f0f1033c400f13c0c7f0313c3c4f33c00cf0333c3c0f0003000cc0303cfc0f3f33c
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc00c333efccf8303eff337f032fc0f83ccdfc3340ccd0c334f00dfc03400cd3c334fccd
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 14568717217
noncomputable def c1412tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc3f3f0ff3c03cf03f3c033f03c3c03f300c3c3f030000c0f0300ccc3f0f0
noncomputable def c1412tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333403cd3c3343f0d0c337f0cdfc03400f13c034f0313ffc3fff0030c4330d
noncomputable def c1412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1412tll c1412tlr
noncomputable def c1412trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cf0c3fc00c3f320c0f80303fc0c8ffcdfff340fcd3cf37f3cd0ff343332
noncomputable def c1412trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcffff3f03cfcf33ffccfc3f3f00cfff03f030fc303f3cf0cffc33c0fc333f
noncomputable def c1412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64707) c1412trl c1412trr
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c1412t⟩
theorem c1412tll_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412tll.values = true := by
  decide +kernel
theorem c1412tlr_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412tlr.values = true := by
  decide +kernel
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1412tll c1412tlr (by decide +kernel) c1412tll_closed c1412tlr_closed
theorem c1412trl_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412trl.values = true := by
  decide +kernel
theorem c1412trr_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412trr.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64707) c1412trl c1412trr (by decide +kernel) c1412trl_closed c1412trr_closed
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 488733537
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc3e33f8ffef3f7ffd30f7c3d33f7c32
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 488773237
noncomputable def c1414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f0c8c3e30f40f1c3c7c3df3330cc333300c00c000c0333c31
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1414t⟩
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  decide +kernel
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 488773257
noncomputable def c1415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc7c3103c4fccf3303ccff300cc3fc3ff0f3c003003c0cf00fc0ccc
noncomputable def c1415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0333f8ffef0c8ffdfff4c3e0ff70fdf3f7c3dc0f4c3d03f73fd
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1415t⟩
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tl.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tr.values = true := by
  decide +kernel
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 488773277
noncomputable def c1416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00f03e30fbc3230f7c3d00f80f130c7c31333003003330ccf3330f1
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1416t⟩
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  decide +kernel
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 488773337
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a432812aca0022a74055d61593401560000a0400000032810001595a450002a2b2b2c000000006000004ad218001560456450002c2b2b2c
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b5f585612cab6c2b27da594e000100d6d7811584b000a0001638002cad258e2adb0ac2af4055d6566c92aca0000e08ab6a2b27da
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736220613309) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b2b5615022b2b4a15922b285608ac00040000), (unpackWindows 5 3 5 0x156d015655940028000), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736220613309) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 488773377
noncomputable def c1418tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c400f10c3c4f0f1fc330f031000c030cc3c333f031
noncomputable def c1418tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc00c333e3ccfbf33e3c0fbf03efc0f7f0320c0f8033e
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1418t⟩
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tl.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tr.values = true := by
  decide +kernel
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 488773437
noncomputable def c1419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c1419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f3f7c3230fbc3df0c40f130f4cfd
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1419t⟩
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tl.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tr.values = true := by
  decide +kernel
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 488773457
noncomputable def c1420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef00cc3df0f7c32f3f3c3100c00fc33f00f1
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1420t⟩
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  decide +kernel
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 488773477
noncomputable def c1421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f0f7c3230fbc3103c4cfc00c00fcf3f0c3d
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1421t⟩
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  decide +kernel
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 488773537
noncomputable def c1422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ffcfff3c3133f3cfc00c03f003f03fc
noncomputable def c1422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330f8cfe3ffbffd30f7c3df3f7c32
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1422t⟩
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tl.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tr.values = true := by
  decide +kernel
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 488773557
noncomputable def c1423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ffcfff3c3133f3cfc00c03f003f03fc
noncomputable def c1423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc3e33f8ffe3ff7ffdf0f7cfd0ff7c32
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1423t⟩
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tl.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tr.values = true := by
  decide +kernel
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 488781217
noncomputable def c1424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d03f43f100c3c3103c4c3d
noncomputable def c1424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccfe3ffbc320ff4ffdfff4c3e
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1424t⟩
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tl.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tr.values = true := by
  decide +kernel
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 488789217
noncomputable def c1425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef00cc3e03f8cfe30f7c3d00c3c3103c7c32
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1425t⟩
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  decide +kernel
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 8296645237
noncomputable def c1426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0f30fbcf1f0cbc3e03c7c0cf0c400c00c30303030cf1
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1426t⟩
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  decide +kernel
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 8296645257
noncomputable def c1427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303fc32c3c4c3230fbc3100c70313030030003300cf0300f1
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1427t⟩
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  decide +kernel
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 8296645297
noncomputable def c1428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f300c003c00fc03f0cbc3103c4c0c00c000cf030c3e
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1428t⟩
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  decide +kernel
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 8296645337
noncomputable def c1429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc3230fbc03f033c3100c000c30300f1
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1429t⟩
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  decide +kernel
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 8296645377
noncomputable def c1430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcbc3103c7c0c00c000c3030c31
noncomputable def c1430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc0300f8c3ef0fbc03
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1430t⟩
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tl.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tr.values = true := by
  decide +kernel
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 8296645397
noncomputable def c1431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc0330f8003003fc3103c4c0c00c000cf033c32
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1431t⟩
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  decide +kernel
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 8296645457
noncomputable def c1432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0c8c3ef00cc31f0c4c3c00c003cf0f00f1
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1432t⟩
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  decide +kernel
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 8296645477
noncomputable def c1433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0c8c3ef00fc3103c4c3c00c003cf0f0c32
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1433t⟩
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  decide +kernel
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 8296645497
noncomputable def c1434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc0330f8c03003fc3103c4c3c00c003cf0f3c32
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1434t⟩
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  decide +kernel
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 8296645597
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fbf32f3cbcf1fcc40f1f0cbf3c0cf0f3c30f00300cc003cf0f3c31
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3cc0ff03ff0f030c303fc0c0033cfbf3ef00fcc3
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 14696701217
noncomputable def c1436tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca04059b2f7bc001677bdef0005580002810166005ef00059e197bc0000000006016598000ba001677c32f0005982f7bc0
noncomputable def c1436tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x282f7c4d000b7c328b4ab28017c4d000b865f13400032f861500017c30a04000619461501560be18540005ef8615
noncomputable def c1436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53002881) c1436tll c1436tlr
noncomputable def c1436trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xab2800899f000acbe1ec8002def87b2594e000100c002e1947b2000b7bdf134ab28000382000a000163800282f87b2
noncomputable def c1436trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x57def7863015f865e18c05782f7863015ecbde18c057df0c853000a0bc26fc002b2f09bf000b7bc26fc0578017863
noncomputable def c1436tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 773392831) c1436trl c1436trr
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724532301) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17be197c02f8bdeecbdc17be197002f8652f860000), (unpackWindows 4 3 5 0x15655940028000), c1436t⟩
theorem c1436tll_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tll.values = true := by
  decide +kernel
theorem c1436tlr_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tlr.values = true := by
  decide +kernel
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53002881) c1436tll c1436tlr (by decide +kernel) c1436tll_closed c1436tlr_closed
theorem c1436trl_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436trl.values = true := by
  decide +kernel
theorem c1436trr_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436trr.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 773392831) c1436trl c1436trr (by decide +kernel) c1436trl_closed c1436trr_closed
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724532301) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 14696709217
noncomputable def c1437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133340f100c3c30f0c4cf1
noncomputable def c1437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0330fcf3e30fbc3e0cfbf3e
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1437t⟩
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tl.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tr.values = true := by
  decide +kernel
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 14696781217
noncomputable def c1438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f40f100c3c30f0c43f1
noncomputable def c1438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0330fccfefff7c3230f8ffe
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1438t⟩
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tl.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tr.values = true := by
  decide +kernel
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 14696789217
noncomputable def c1439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ffff83fe3ffbc03f0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1439t⟩
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  decide +kernel
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 21096645237
noncomputable def c1440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3ff0c80f1c3c4c3ef3330cc333300c00c000c0333c31
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1440t⟩
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  decide +kernel
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 21096645277
noncomputable def c1441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330ff03ef0c803e30f80f130c7c31333003003330ccf3330f1
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1441t⟩
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  decide +kernel
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 21096645337
noncomputable def c1442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc40f1f3300cc3333c313c33c0c0c3000c00c03303033f0c
noncomputable def c1442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fff03f30fc3ffcfbc3e3cfbcf2f0cbf3230fbc03
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1442t⟩
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tl.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tr.values = true := by
  decide +kernel
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 21096645377
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c400f10c3c4f0f1fc330f031000c030cc3c333f031
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fff33efc00cf03f00cf8333e0c0f8f03efc0f8f33e
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 21096645397
noncomputable def c1444t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2aca0021e7c002a1ec8af0001162100c00021084030000c42100c000322c403000a000163800000032812aca0000e080003d9161400000000600055810f61401560000a056538000403
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3d91021ec8b10f64588621084200040000), (unpackWindows 4 3 5 0x15655940028000), c1444t⟩
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444t.values = true := by
  decide +kernel
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 21096645477
noncomputable def c1445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc3ef00fc3103c4cfc00c00fcf3f3c32
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1445t⟩
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  decide +kernel
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 21096645497
noncomputable def c1446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc3230fbc03f3f3c3100c00fc33f00f1
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1446t⟩
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  decide +kernel
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 21096645597
noncomputable def c1447t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2aca0021e7c002a1ed8af000116a100c00021084030000d42100c000362d403000a000163800000032812aca0000e080003db169400000000600055810f69401560000a056538000403
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3db1021ed8b50f6c5a86a1084200040000), (unpackWindows 4 3 5 0x15655940028000), c1447t⟩
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447t.values = true := by
  decide +kernel
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 744653537
noncomputable def c1448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1cff3c31c3f303c03f03fc3fc3cf00fc3c3000c303033c3ff0
noncomputable def c1448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc33f0fbc3230f8cfe3f37ccd0f37c0df3c43f13337fcd
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1448t⟩
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tl.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tr.values = true := by
  decide +kernel
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 21224677217
noncomputable def c1449tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3cf00fc33f003c30f000c0c30f0c0cf0
noncomputable def c1449tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3fc7ff1f0343f1f0c40f1c3c73f1
noncomputable def c1449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1449tll c1449tlr
noncomputable def c1449trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbc3230f8cfecf34fcd3337ccd0f37fcd
noncomputable def c1449trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03ffffb033f0cf03f
noncomputable def c1449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1449trl c1449trr
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1449t⟩
theorem c1449tll_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tll.values = true := by
  decide +kernel
theorem c1449tlr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tlr.values = true := by
  decide +kernel
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1449tll c1449tlr (by decide +kernel) c1449tll_closed c1449tlr_closed
theorem c1449trl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449trl.values = true := by
  decide +kernel
theorem c1449trr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449trr.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1449trl c1449trr (by decide +kernel) c1449trl_closed c1449trr_closed
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 744693237
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf133c7f0c0c30f0cf0c70f03033c3000c303003c3c0c
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3330fbc3e33f8ccdf337ff10fc4ff1f037c32
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 744693257
noncomputable def c1451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33f3370f13337c32f0c4f0cfc3030c00c3c30cc300f1
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1451t⟩
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  decide +kernel
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 744693297
noncomputable def c1452tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c30030cc0c30300c3ccc3f330cc030333030cc3c33000cc00030cc0c3f030c0cc33330
noncomputable def c1452tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf1333c7ccf1033c4f0f1fc3c70cf1003c4f031fc0c4f30c0cc33330cfcc3300f1
noncomputable def c1452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c1452tll c1452tlr
noncomputable def c1452trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0323f337fccd0f334cccdf33373ccd03334f0cdfc334c0cd3f3c7fcf1f03370ccd
noncomputable def c1452trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf3c33ccccf3f03cf00f3303cc0cf3fc0cff33e300cf333efc0f8333e3ccf800f3
noncomputable def c1452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1452trl c1452trr
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1452t⟩
theorem c1452tll_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tll.values = true := by
  decide +kernel
theorem c1452tlr_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tlr.values = true := by
  decide +kernel
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c1452tll c1452tlr (by decide +kernel) c1452tll_closed c1452tlr_closed
theorem c1452trl_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452trl.values = true := by
  decide +kernel
theorem c1452trr_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452trr.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1452trl c1452trr (by decide +kernel) c1452trl_closed c1452trr_closed
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 744693337
noncomputable def c1453tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7c67a6e9b6005580002810156dd5a8f0ab7e9bab447c6601e9b600005a98a142aca01eac70000531418000000000600a74800018001563d5a850002ead4c2c
noncomputable def c1453tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5be23d5a74d6f8b7569d3000b4c51638ab7ead48e2594e000120c055da987d12aca0000e096f88f4dd4d00018a0ca056538003d255be2dd37534002800058e
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a6e803d5a986eac3d5a98a6ad46e9a3d340018000), (unpackWindows 7 3 5 0xb7c4ab780ab594e55940028000), c1453t⟩
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tl.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tr.values = true := by
  decide +kernel
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 744693357
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1880ca040558f568159beba6e9b6005580002810000000ca04002ead0c2c2ae7a6eacf0000431018000000000600a7480001802aca01eac726fa807a6d8
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5cde3d5ab0d737b756ac3000b0c41638ab9ead07e2594e000120d737b74dd552aca0000e08055b75684d594e000f494055da189c15cde3d37554002800058e
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94472213) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a6e803d5a186eac3d5a1886ad06e9a3d340018000), (unpackWindows 7 3 5 0x55cd73780ab594e55940028000), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94472213) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 744693437
noncomputable def c1455tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0f3f0fcfc03ff03c3c3f0f0000c3f03003cc033f0
noncomputable def c1455tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c43f3c3fcf3ff3c3ccf3f33c3c0f3f03c0ccf00f3c
noncomputable def c1455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1455tll c1455tlr
noncomputable def c1455trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3433cd3cf37f3cdfc034f0cd033c4f3f13ffc7f0cd
noncomputable def c1455trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f033fc3fbf3feffff8303e3ff37ffcdfc0c83f3e
noncomputable def c1455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1455trl c1455trr
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1455t⟩
theorem c1455tll_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tll.values = true := by
  decide +kernel
theorem c1455tlr_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tlr.values = true := by
  decide +kernel
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1455tll c1455tlr (by decide +kernel) c1455tll_closed c1455tlr_closed
theorem c1455trl_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455trl.values = true := by
  decide +kernel
theorem c1455trr_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455trr.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1455trl c1455trr (by decide +kernel) c1455trl_closed c1455trr_closed
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 744693457
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3330fbc3ef337cf13337c3203c7f3cf0c433c00c3c303cf0cf1
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 744693497
noncomputable def c1457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3f0c8ccdf334c3ef0c4f3cfcf3c3c00c3c300cf00f1
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1457t⟩
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  decide +kernel
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 744693537
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcff033fc3cff3fcfc0f3f0fcfc00ff03f3c3ccf3f33c03fc00030fc0c003f00ccf00cfc
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0cc33fe0fffbf0323cf34ffcd0c0fbf0cd03fc4f0cd3c0c43ffc3fff3fffc003c4fccd
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 744693557
noncomputable def c1459tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f1033c400f13c0c7f0313c3c4333c3ccf00330000c3f03000cf3f33c
noncomputable def c1459tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33efc0cff03efc0c8303e0ccf83ccd3f337f0cdff3c4f0cd03337fccd
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1459t⟩
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tl.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tr.values = true := by
  decide +kernel
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 744701217
noncomputable def c1460tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb19d1ef7e02c6601bdf80b198def7e02c66f7bdf80b19bf147b000000000600a7480001802c663c51ec0b1980037e0
noncomputable def c1460tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16538003c250000fc5185400051966152aca01e287400032cc28101560000a04000000328100018a30a040558f14615
noncomputable def c1460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762862696416) c1460tll c1460tlr
noncomputable def c1460trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xab280003820162f7bf134058d1efc4d01638a3f134058806fc4d000a37e2914002bdf8a45000b47e29140588defc4d
noncomputable def c1460trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x58e28c9db016237e274c058bdf89d3016347e274d6538000483000a3c522c8002bf148b2000b465a2c805880789d3
noncomputable def c1460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c1460trl c1460trr
noncomputable def c1460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 774425389) c1460tl c1460tr
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x147e1efc0df800f14659f8a0f14c51f47bdef78def00df8a300018000), (unpackWindows 6 3 5 0x5880ab594e55940028000), c1460t⟩
theorem c1460tll_closed : every (GhostNGram.checkLocal c1460M c1460S 2) c1460tll.values = true := by
  decide +kernel
theorem c1460tlr_closed : every (GhostNGram.checkLocal c1460M c1460S 2) c1460tlr.values = true := by
  decide +kernel
theorem c1460tl_closed : every (GhostNGram.checkLocal c1460M c1460S 2) c1460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762862696416) c1460tll c1460tlr (by decide +kernel) c1460tll_closed c1460tlr_closed
theorem c1460trl_closed : every (GhostNGram.checkLocal c1460M c1460S 2) c1460trl.values = true := by
  decide +kernel
theorem c1460trr_closed : every (GhostNGram.checkLocal c1460M c1460S 2) c1460trr.values = true := by
  decide +kernel
theorem c1460tr_closed : every (GhostNGram.checkLocal c1460M c1460S 2) c1460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c1460trl c1460trr (by decide +kernel) c1460trl_closed c1460trr_closed
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 2) c1460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 774425389) c1460tl c1460tr (by decide +kernel) c1460tl_closed c1460tr_closed
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 744709217
noncomputable def c1461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333cfbf3ef0fbc3230f833e3334cf1f3c7c3100c3c3003c7ccd
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1461t⟩
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  decide +kernel
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 2024717217
noncomputable def c1462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff1f0343f133c7cf13fc70f0f0c7c3000c303003c00f1
noncomputable def c1462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3ccfef3f8c3ef337c32f0fbc33
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1462t⟩
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tl.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tr.values = true := by
  decide +kernel
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 3304717217
noncomputable def c1463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3cc3ef0cf30ff3370f13337c3100c3c3003c7c32
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1463t⟩
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  decide +kernel
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 4584717217
noncomputable def c1464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccdc0c80f100c3c30f0c70f1
noncomputable def c1464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3fc33c3c8c3e30ccc0f
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1464t⟩
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tl.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tr.values = true := by
  decide +kernel
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 9704717217
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4192615594e000e89405580002810000000ca040558e906150012f7bdf40004c9ef7d000000000600a74800018000130649ec0004b24f7d0
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb48324bc0003df4483000127d120cab2807481f000a00016396538000483000127be894000324fa252aca0000e08000324c483
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64944677) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x7483243a41927c9ef7bdf48300018000), (unpackWindows 5 3 5 0xab594e55940028000), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64944677) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 10984717217
noncomputable def c1466tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c8f0f2003c4f0cdfc33433313ccc4f031000c3f030fc0c7f331
noncomputable def c1466tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3ff30ffc0cff00f0cc3c3c3e3f0fbf03e0c0f8f03e030fbfc3e
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1466t⟩
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tl.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tr.values = true := by
  decide +kernel
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 16104717217
noncomputable def c1467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff0fbc3230fbc333334cf1f3c7c3100c3c3003c7ccd
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1467t⟩
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  decide +kernel
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 17384717217
noncomputable def c1468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff0cfcf230fbc3ff0c8ccdf337c3100c3c3003c4cf2
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1468t⟩
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  decide +kernel
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 22504717217
noncomputable def c1469tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c43ff03c0c43cf0000c3f0300c3c033f0
noncomputable def c1469tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3334f0cdfc334fcf13c3c7f0f1033c7fcf1
noncomputable def c1469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1469tll c1469tlr
noncomputable def c1469tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccfc333f3ccfc0f33fc0cc033300cfc333e0c0fbf03e03f34fccdff33403cdfc0cbf33e
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1469t⟩
theorem c1469tll_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469tll.values = true := by
  decide +kernel
theorem c1469tlr_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469tlr.values = true := by
  decide +kernel
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1469tll c1469tlr (by decide +kernel) c1469tll_closed c1469tlr_closed
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469tr.values = true := by
  decide +kernel
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 744733537
noncomputable def c1470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c1470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3e33f8ffef3f7ffd0fc7c3d33f7c32
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1470t⟩
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tl.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tr.values = true := by
  decide +kernel
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 744773237
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f303cccf300cc00c3c3000330cc
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3230f8cfdf0c40f1c3c7cfd
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 744773257
noncomputable def c1472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1f0c40f13f33ccc0f33fccffc03f03fc0cf000c3c30f3c0ccc
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3330fbffdf0c8cfecff7cfd0ff70fdf0f40fd33f4ffd
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1472t⟩
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tl.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 744773277
noncomputable def c1473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4fccff30c31c3303cc00c3c3003333cc
noncomputable def c1473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3e03fb0fef3f7c32c3c4c3d33f403e
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1473t⟩
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tl.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tr.values = true := by
  decide +kernel
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
