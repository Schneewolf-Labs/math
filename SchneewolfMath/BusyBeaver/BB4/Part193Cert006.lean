import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c639M : Machine 4 := unpackMachine4 7704279277
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1d7700039dd000086d0a0400380086b98420002a132ee8000a84c7420002a13000000032813bae0021cd00038003714000e86d1c51d0c800018000000000602eeb800018084320000601d77000a84c
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7426000143e109800050f01dc0436f49d080000caa842000032aaee9800050f75dc0002e88077000040e0000043687800000653827420000e79610800039e50000da14e0aee80000caa
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3223372970469) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x21b4021a00200018000), (unpackWindows 8 3 5 0x3baf0841d085dd075dc03b80038000), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3223372970469) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 10264279277
noncomputable def c640tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc33300ccf030330ccccc330f0000c33030cf0c33cf0
noncomputable def c640tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f43331cccc400f10f0c73c310f3303031cc0c40331
noncomputable def c640tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c640tll c640tlr
noncomputable def c640trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33038ccf200fc8c00e30cc8c0f230ff4c032330c80cf2
noncomputable def c640trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccfcf03f330fcc33cccce00338c0ce0333b300f
noncomputable def c640tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c640trl c640trr
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c640t⟩
theorem c640tll_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tll.values = true := by
  decide +kernel
theorem c640tlr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tlr.values = true := by
  decide +kernel
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c640tll c640tlr (by decide +kernel) c640tll_closed c640tlr_closed
theorem c640trl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640trl.values = true := by
  decide +kernel
theorem c640trr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640trr.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c640trl c640trr (by decide +kernel) c640trl_closed c640trr_closed
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 14104279277
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d1b8003bad8dee000eeb400021b22813baa0021cd00000003281aba2000eeb6aea8000180000e000dc52375800018000000000601d158000180bdd60000600003a1b2714
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8dee000163ef7b800058f01dc0436b2aae8800058f746e000163c077000040e000004364780000065382000e0021ae5d5700038d50000d914e09d570000aa2
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262967200685) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x21b2021a00200018000), (unpackWindows 9 3 5 0x5ef78deee8dceead5d1755c03b80038000), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262967200685) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 16664279277
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d15800389d000e0021ae40000003281000086c8a05715800389d000e000dc50003a1b2714000000006022b38000180abaa0000600eea8008734
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaba2000163dd570000aa201dc0436b2a2b8800058f0000d914e08077000040e5c560000e09d15800038200000194e08000010d91e
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016218724565) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x21b2021a00200018000), (unpackWindows 9 3 5 0x1dd5aba315c5d5700ee7456b8ac0038000), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016218724565) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 20504279277
noncomputable def c643tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2197801a8343c3200220d1ef7801a834cbde006a0d0003800381400000000601f0c8000180cc320000600003a1b6814
noncomputable def c643tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x86600069b25ef8001a6c9cbe00069b2400021b6281cbe0002e552198000b9540000000ca0400380086c1
noncomputable def c643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128156342612) c643tll c643tlr
noncomputable def c643trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x33090000d2e00000436c7a1980000ca27c2400034b800036c5382cbe0000eb961980003ae500000194e08078000040e
noncomputable def c643trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcc2a000163f2f80000cea7c2a000163c078010dcdacbde0d35f0a197834d7c23c320d35f09ef80000cea
noncomputable def c643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128025540546) c643trl c643trr
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128156310245) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xd21b6021a00200018000), (unpackWindows 10 3 5 0xf0cc330cbe0f7c0078432fcbdef7bc0038000), c643t⟩
theorem c643tll_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tll.values = true := by
  decide +kernel
theorem c643tlr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tlr.values = true := by
  decide +kernel
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128156342612) c643tll c643tlr (by decide +kernel) c643tll_closed c643tlr_closed
theorem c643trl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643trl.values = true := by
  decide +kernel
theorem c643trr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643trr.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128025540546) c643trl c643trr (by decide +kernel) c643trl_closed c643trr_closed
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128156310245) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 21784279277
noncomputable def c644tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc33300ccf030330ccccc330f0000c33030cf0c33cf0
noncomputable def c644tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f43331cccc400f10f0c73c310f3303031cc0c40331
noncomputable def c644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c644tll c644tlr
noncomputable def c644trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33038ccf200fc8c00e30cc8c0f230ff4c032330c80cf2
noncomputable def c644trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cffcf0ff333fcc3fcccce00338c0ce0333b303f
noncomputable def c644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c644trl c644trr
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c644t⟩
theorem c644tll_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tll.values = true := by
  decide +kernel
theorem c644tlr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tlr.values = true := by
  decide +kernel
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c644tll c644tlr (by decide +kernel) c644tll_closed c644tlr_closed
theorem c644trl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trl.values = true := by
  decide +kernel
theorem c644trr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trr.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c644trl c644trr (by decide +kernel) c644trl_closed c644trr_closed
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 2) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 23064279277
noncomputable def c645tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0cccc303f0ccf0333ff0cc030330ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c645tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf10fcc73f310ccc73c3100cc73331cc0c73fcc0c0c73ccccc3303cccccf303c31
noncomputable def c645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c645tll c645tlr
noncomputable def c645trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc0e33fc8c00e00fc80cf2333c8c3f233cc8cc3230cc8cffd333f4c3fd300c8c0f2
noncomputable def c645trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fffcf3ff33ffcfcff3c3fcccff30ff33f38ccce30f38c0ce33c3800ce0333b303f
noncomputable def c645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c645trl c645trr
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c645t⟩
theorem c645tll_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tll.values = true := by
  decide +kernel
theorem c645tlr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tlr.values = true := by
  decide +kernel
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c645tll c645tlr (by decide +kernel) c645tll_closed c645tlr_closed
theorem c645trl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645trl.values = true := by
  decide +kernel
theorem c645trr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645trr.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c645trl c645trr (by decide +kernel) c645trl_closed c645trr_closed
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 88319277
noncomputable def c646tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x339c800872c3bae0021cb1d7c800872cbe720021cb0003800371400000000602eeb8000180cbae0000600003a174714
noncomputable def c646tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d7700039dd75d80021706f9600085c1ce5800217040002174281be58000e133396000384c0000000ca0400380085b9
noncomputable def c646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2024540223564) c646tll c646tlr
noncomputable def c646trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f970000ba2cb200001038000010ba1e75dc0002e88077000040ece5c000e77400000653820000ba14e0aec8000040e
noncomputable def c646trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x339c807363b3bae01cd8edd7c807363bbe7201cd8ef39c810bcb23bae042f2c9d7c810bcb2be72042f2c8077010bbd2
noncomputable def c646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3545227070370) c646trl c646trr
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3270349175261) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2174021600200018000), (unpackWindows 13 3 5 0x6739be72ebe4eebe72ebe5cebb8077672cbe58ebb00038000), c646t⟩
theorem c646tll_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tll.values = true := by
  decide +kernel
theorem c646tlr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tlr.values = true := by
  decide +kernel
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2024540223564) c646tll c646tlr (by decide +kernel) c646tll_closed c646tlr_closed
theorem c646trl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646trl.values = true := by
  decide +kernel
theorem c646trr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646trr.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3545227070370) c646trl c646trr (by decide +kernel) c646trl_closed c646trr_closed
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3270349175261) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 152319277
noncomputable def c647tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc33300ccf030330ccccc330f0000c33030cf0c33cf0
noncomputable def c647tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf100cc43331cccc43c310f3303031cc0c73c31
noncomputable def c647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c647tll c647tlr
noncomputable def c647trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300380cf2333c803f2330c8c332333f4c3fd300c8c0f2
noncomputable def c647trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc30cf0f33c30ff0c0cce30c3800ce30338ccce
noncomputable def c647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c647trl c647trr
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0xcc3300), c647t⟩
theorem c647tll_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tll.values = true := by
  decide +kernel
theorem c647tlr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tlr.values = true := by
  decide +kernel
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c647tll c647tlr (by decide +kernel) c647tll_closed c647tlr_closed
theorem c647trl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647trl.values = true := by
  decide +kernel
theorem c647trr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647trr.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c647trl c647trr (by decide +kernel) c647trl_closed c647trr_closed
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 216319277
noncomputable def c648tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc303f0ccf0333ff0cc030330ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c648tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccc43f3100cc43c31cf0c433310c0c733cccff303ccc0c33330cccf3333031
noncomputable def c648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c648tll c648tlr
noncomputable def c648trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc8c3f2033c8cf32303c8ccf2330c8cffd300c8ccfd003c4c0fd30ff4c332
noncomputable def c648trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff0f3fc30cf0cc3ce33f3b33c30333800ce30338c30e30038cc0e33c38ccce
noncomputable def c648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c648trl c648trr
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c648t⟩
theorem c648tll_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tll.values = true := by
  decide +kernel
theorem c648tlr_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tlr.values = true := by
  decide +kernel
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c648tll c648tlr (by decide +kernel) c648tll_closed c648tlr_closed
theorem c648trl_closed : every (GhostNGram.checkLocal c648M c648S 2) c648trl.values = true := by
  decide +kernel
theorem c648trr_closed : every (GhostNGram.checkLocal c648M c648S 2) c648trr.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c648trl c648trr (by decide +kernel) c648trl_closed c648trr_closed
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 2) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 408319277
noncomputable def c649tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x853a000e570076a17882c3b5a85e20b1ad6a17882c000e85e2050f0d800882c0000000060370d8000180000e000e051b0d800882c
noncomputable def c649tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ad821785d1853a002172407821785d13b6085e174400021782813b603bba9b1ad80eeea6c0000000ca0400380085c1
noncomputable def c649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32227912300) c649tll c649tlr
noncomputable def c649trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3af0b6c286e00003688f0a0077eba6c2801dfaea9d9000040e00000194e080002f0538201e00001038000010bc1e
noncomputable def c649trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b0d80777433c28042f1d9b0a010bc763c3601ddd0ced8010bde23b5abc2db09ad6af0b6c201e0042f789ad8010bde2
noncomputable def c649tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31858931394) c649trl c649trr
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2317134871533) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x10bc0077021600200018000), (unpackWindows 14 3 5 0x214eb61b3c36d850f0a43706b6076c007835ad3b5a03b40038000), c649t⟩
theorem c649tll_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tll.values = true := by
  decide +kernel
theorem c649tlr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tlr.values = true := by
  decide +kernel
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32227912300) c649tll c649tlr (by decide +kernel) c649tll_closed c649tlr_closed
theorem c649trl_closed : every (GhostNGram.checkLocal c649M c649S 2) c649trl.values = true := by
  decide +kernel
theorem c649trr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649trr.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31858931394) c649trl c649trr (by decide +kernel) c649trl_closed c649trr_closed
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 2) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2317134871533) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 472319277
noncomputable def c650tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3303f0ccfc30330ccc0333c0cccc3333f0cc3c33cf0cccc00030cc0c33c30cfcc33ff0
noncomputable def c650tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cf400f100cf43f310ccc73331cfcc73c31cc0c43c31cff303ccccf33333cc0c0c40331
noncomputable def c650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c650tll c650tlr
noncomputable def c650trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30038c3f233fc8ccf2303c80cf200fc8c332300c8cc3230ff4cf3d303f4ccfd33ff4cf32
noncomputable def c650trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc3ccf0c3fc3cf30c0cc30f30c33c330f380cce3333800ce30c38cf0e30338cfce
noncomputable def c650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c650trl c650trr
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c650t⟩
theorem c650tll_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tll.values = true := by
  decide +kernel
theorem c650tlr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tlr.values = true := by
  decide +kernel
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c650tll c650tlr (by decide +kernel) c650tll_closed c650tlr_closed
theorem c650trl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650trl.values = true := by
  decide +kernel
theorem c650trr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650trr.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c650trl c650trr (by decide +kernel) c650trl_closed c650trr_closed
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 2) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 536319277
noncomputable def c651tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc30330cccc303c0c0c033300ccf03333f0cc3c33cf0cccc00030cc0c33c30cfcc33ff0
noncomputable def c651tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f310ccc73331cf0c40c310f0c403310c0c733cccff303ccc0c33330cccf3333031
noncomputable def c651tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c651tll c651tlr
noncomputable def c651trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f2333c803f2303c8cf32003c80cf2330c8cffd300c8ccfd003c4c0fd30ff4c332
noncomputable def c651trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc3ccf0c3fc333f38ccce30f3833c330338cf0e00338c30e30038cc0e03c380cce
noncomputable def c651tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c651trl c651trr
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c651t⟩
theorem c651tll_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tll.values = true := by
  decide +kernel
theorem c651tlr_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tlr.values = true := by
  decide +kernel
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c651tll c651tlr (by decide +kernel) c651tll_closed c651tlr_closed
theorem c651trl_closed : every (GhostNGram.checkLocal c651M c651S 2) c651trl.values = true := by
  decide +kernel
theorem c651trr_closed : every (GhostNGram.checkLocal c651M c651S 2) c651trr.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c651trl c651trr (by decide +kernel) c651trl_closed c651trr_closed
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 2) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 728319277
noncomputable def c652tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76a17884c6c2e0021cb1d76800384c85da000e130003a17471400000000602eeb8000180000e000dc50eeb800872c
noncomputable def c652tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7721789dd85da0021705d7700039dd85dc000e77400380085b96b5a85e21300000003281000085d0a05d7680085c1
noncomputable def c652tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019687176268) c652tll c652tlr
noncomputable def c652trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xeeb810bc360000042e879d770000ba285dc0002e88077000040e6b6085e277400000653820000ba14e0aed8000040e
noncomputable def c652trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ad6af136c3000ebc4daec076af136c33b5abc4db0ceeb80736bb01dc042ef48ed8010bbe26b60042ef89b0b80736bb
noncomputable def c652tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1858513976374) c652trl c652trr
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020089829853) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x10bc2174021600200018000), (unpackWindows 14 3 5 0x1b0b9dd76b6076c21773aee01dd0bb5d76b5ad3b5a03b40038000), c652t⟩
theorem c652tll_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tll.values = true := by
  decide +kernel
theorem c652tlr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tlr.values = true := by
  decide +kernel
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019687176268) c652tll c652tlr (by decide +kernel) c652tll_closed c652tlr_closed
theorem c652trl_closed : every (GhostNGram.checkLocal c652M c652S 2) c652trl.values = true := by
  decide +kernel
theorem c652trr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652trr.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1858513976374) c652trl c652trr (by decide +kernel) c652trl_closed c652trr_closed
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 2) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020089829853) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
