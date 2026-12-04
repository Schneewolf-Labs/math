import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c1637M : Machine 4 := unpackMachine4 14127736677
noncomputable def c1637tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x62e767d92f26b9d9f64bc62e601d92f26b980764bc001967d92f18b9800048c9ae600012326b98000180000000006008b980001800008000123000600764bc
noncomputable def c1637tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18b9da967d09ae76a59f418b9d9f67d09ae767d9f400065a967d062e601d9f426b980767d062e76a592f26b9da964bc001801d9f4000659f67d0
noncomputable def c1637tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1705600188) c1637tlll c1637tllr
noncomputable def c1637tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b3d8c40003ecf63100196a5a8b58b9da96a2d9ae76a5a8b400659f6a2d62e767da8b58b98076a2d00003b518440020076a2d9ae601da8b66b9d9f6a2d
noncomputable def c1637tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1735d2cfb4d03163b52d340c5becfb4d5cd6fb3ed340c5d2cfb4d5cd6000ed340c58ecfb4d0000fb518c400052d46310116000ed357358ecfb4d
noncomputable def c1637tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86832689) c1637tlrl c1637tlrr
noncomputable def c1637tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1637tll c1637tlr
noncomputable def c1637trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x62e601c569a6b980715a662e6001d69a6b980075a6001801c569804480003825cd20000e080c5d2d4b4d0316fb52d35735bed4b4d5cd74b52d3400200075a6
noncomputable def c1637trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc4becf8da5cd2fb3e36973480038da03123b3e3697348ecf8da62e76a4569a6b9da915a662e767c569a6b9d9f15a600196a456980c480038da
noncomputable def c1637trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1704924582) c1637trll c1637trlr
noncomputable def c1637trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc580039c75cd6000e71d734d2d48da0116000267d735800099f0312fb52369734bed48da5cd34b3e3680c48ed48da5cd23b523680c4d2d48da
noncomputable def c1637trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc5d2d49c75cd74b5271d7358ed49c70316fb5271d735bed49c703174b3e71d735d2cf9c75cd63b3e71c0c5becf9c75cd6fb3e71c0c58ed49c7
noncomputable def c1637trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53031532999) c1637trrl c1637trrr
noncomputable def c1637tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52834400474) c1637trl c1637trr
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594924813133) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16a5acfb0076a5a8fb5076a52cf7d9e3b3c0018000), (unpackWindows 8 3 5 0x9ae6c5cc0062e6b0316022c0020000), c1637t⟩
theorem c1637tlll_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tlll.values = true := by
  decide +kernel
theorem c1637tllr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tllr.values = true := by
  decide +kernel
theorem c1637tll_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1705600188) c1637tlll c1637tllr (by decide +kernel) c1637tlll_closed c1637tllr_closed
theorem c1637tlrl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tlrl.values = true := by
  decide +kernel
theorem c1637tlrr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tlrr.values = true := by
  decide +kernel
theorem c1637tlr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86832689) c1637tlrl c1637tlrr (by decide +kernel) c1637tlrl_closed c1637tlrr_closed
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1637tll c1637tlr (by decide +kernel) c1637tll_closed c1637tlr_closed
theorem c1637trll_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637trll.values = true := by
  decide +kernel
theorem c1637trlr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637trlr.values = true := by
  decide +kernel
theorem c1637trl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1704924582) c1637trll c1637trlr (by decide +kernel) c1637trll_closed c1637trlr_closed
theorem c1637trrl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637trrl.values = true := by
  decide +kernel
theorem c1637trrr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637trrr.values = true := by
  decide +kernel
theorem c1637trr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53031532999) c1637trrl c1637trrr (by decide +kernel) c1637trrl_closed c1637trrr_closed
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52834400474) c1637trl c1637trr (by decide +kernel) c1637trl_closed c1637trr_closed
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594924813133) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 14127808677
noncomputable def c1638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3f8c3f03fbcfd30c8cfe0304ffcfff003c00c3c300ff0cfd
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1638t⟩
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  decide +kernel
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 14127816677
noncomputable def c1639tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x84eb700fbb9b484eb70000048cbceb70000048c0001000fbb9b4011f900000180addf900000180000000000018084eab00000180bceab00000180000040000048c
noncomputable def c1639tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xbceb70007d9ecbceb7eefbb9b4000100007d9ec84eb70007d9ec00010eefbb9b400010db7bb9b484eb7db7bb9b4bceb7db7bb9b484eb7eefbb9b4
noncomputable def c1639tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3323510134651316) c1639tlll c1639tllr
noncomputable def c1639tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1000fbb6cd000001f76d841000006f76d84100000df76d841000040007ddbd84eb70007ddbd0000000fbb8110427500003eadade7500003eadbceb70007ddbd
noncomputable def c1639tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9d6f30007ddd584eb7eefbb6cdbceb7eefbb6cd002130007ddd5bceb7db7bb6cdbceb700fbb6cd00010db7bb6cd84eb7db7bb6cd00010eefbb6cd
noncomputable def c1639tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2338347716163277) c1639tlrl c1639tlrr
noncomputable def c1639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12801) c1639tll c1639tlr
noncomputable def c1639trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x427500fbbeddade756f76dedd04275df76deddade75df76dedd042751f76deddade751f76dedd9d6f3eedbddd5002131f77ddd59d6f31f77ddd5042756f76dedd
noncomputable def c1639trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9d6f30007daee84eb7000077a6bceb7000077a6002130007daee9d6e9000003820008f00003ee59d6ef00003ee5000890000038200004000077a6
noncomputable def c1639trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3059343876144861) c1639trll c1639trlr
noncomputable def c1639trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9d6ef00000c9f042750000058fade750000058f0008f00000c9f0021300003af69d6f3eedbdaee002131f77daee9d6f31f77daee9d6f300003af6
noncomputable def c1639trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xade7500fbbbf704275df76dbf7ade75df76dbf70427500fbbbf7042756f76dbf7ade7500003bf7042751f76dbf7ade751f76dbf7ade756f76dbf7
noncomputable def c1639trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 73070278622199) c1639trrl c1639trrr
noncomputable def c1639tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2284635020014) c1639trl c1639trr
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2284635020757) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 5 0x1f77deedbd0007deefbbdb7bb00fbbdf76d6f76d1f76d0000300000), (unpackWindows 11 4 5 0xbceb784eb7ade75042759d6f300213000109d6ef0008f0000400000), c1639t⟩
theorem c1639tlll_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639tlll.values = true := by
  decide +kernel
theorem c1639tllr_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639tllr.values = true := by
  decide +kernel
theorem c1639tll_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3323510134651316) c1639tlll c1639tllr (by decide +kernel) c1639tlll_closed c1639tllr_closed
theorem c1639tlrl_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639tlrl.values = true := by
  decide +kernel
theorem c1639tlrr_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639tlrr.values = true := by
  decide +kernel
theorem c1639tlr_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2338347716163277) c1639tlrl c1639tlrr (by decide +kernel) c1639tlrl_closed c1639tlrr_closed
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12801) c1639tll c1639tlr (by decide +kernel) c1639tll_closed c1639tlr_closed
theorem c1639trll_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639trll.values = true := by
  decide +kernel
theorem c1639trlr_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639trlr.values = true := by
  decide +kernel
theorem c1639trl_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3059343876144861) c1639trll c1639trlr (by decide +kernel) c1639trll_closed c1639trlr_closed
theorem c1639trrl_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639trrl.values = true := by
  decide +kernel
theorem c1639trrr_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639trrr.values = true := by
  decide +kernel
theorem c1639trr_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 73070278622199) c1639trrl c1639trrr (by decide +kernel) c1639trrl_closed c1639trrr_closed
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2284635020014) c1639trl c1639trr (by decide +kernel) c1639trl_closed c1639trr_closed
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2284635020757) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 14127824677
noncomputable def c1640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30cbc3c00c3c3000f00c1
noncomputable def c1640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fcffe33fbcfe0ffbffe
noncomputable def c1640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1640tl c1640tr
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1640t⟩
theorem c1640tl_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tl.values = true := by
  decide +kernel
theorem c1640tr_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tr.values = true := by
  decide +kernel
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1640tl c1640tr (by decide +kernel) c1640tl_closed c1640tr_closed
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 21103680677
noncomputable def c1641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30f80fef00c0c100c003c03f0c32
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1641t⟩
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  decide +kernel
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 21743680677
noncomputable def c1642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ffcfff00c133f3cfc00c003c03f03fc
noncomputable def c1642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffcfef0f80fe33fbc33
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1642t⟩
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tl.values = true := by
  decide +kernel
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tr.values = true := by
  decide +kernel
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 21807728677
noncomputable def c1643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80cd0f3433c00c033000f00c1
noncomputable def c1643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fc3fe33c8ff203f8c3f
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1643t⟩
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tl.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tr.values = true := by
  decide +kernel
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 21807808677
noncomputable def c1644t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f3c0fc00fe0c3f430320c3f800c103f04003c000c003f000ff000fd
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1644t⟩
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644t.values = true := by
  decide +kernel
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 24751680677
noncomputable def c1645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8f3233c833c00c033000f00c1
noncomputable def c1645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcf3f0ff83c330fc0ff
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1645t⟩
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tl.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tr.values = true := by
  decide +kernel
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 24815680677
noncomputable def c1646tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fe0cff83032003040fc1003f803fc03ff00ff0000c003f0000f00f01
noncomputable def c1646tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff3fffcf3ff00ffc33ff03ffc00ff0c3fc303f00f0c0fc33c0fcf0ff
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1646t⟩
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tl.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tr.values = true := by
  decide +kernel
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 25391680677
noncomputable def c1647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e03043c130c8cfcf3f003c00c03f003f03fc
noncomputable def c1647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc3333f8ffe0fcc0ff
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1647t⟩
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tl.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tr.values = true := by
  decide +kernel
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 25455680677
noncomputable def c1648tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff803f3003f830fe0cff800c103f0403fc000c0003c03ff03032
noncomputable def c1648tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffc33ff3cffc0fff0c3fcf0ff0c0fcf03f003fc03ff
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1648t⟩
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tl.values = true := by
  decide +kernel
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tr.values = true := by
  decide +kernel
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 2617312677
noncomputable def c1649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe003c0cd30c8c3e00040c100c003c03f03c1
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1649t⟩
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  decide +kernel
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 15417312677
noncomputable def c1650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304c0103070c1c0f00fc00c303000f30fc
noncomputable def c1650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f80fec3fb0cdcf04fc10334c32
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1650t⟩
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tl.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tr.values = true := by
  decide +kernel
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 825352677
noncomputable def c1651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf070c13307cc103f30fc00c003cc0f00c1
noncomputable def c1651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccf0fe0ccf33330c8c3eff040cdc3340fe
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1651t⟩
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tl.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tr.values = true := by
  decide +kernel
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 2617392677
noncomputable def c1652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c3070fc00c003c03f3001
noncomputable def c1652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec3f8c323f040fdc3f4c3e
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1652t⟩
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tl.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tr.values = true := by
  decide +kernel
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 15417392677
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f307c0103070c1c0f00fc00c303000f30fc
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc3e03fb0fe03f70fdcf04fc1ff04c32
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 191688677
noncomputable def c1654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80fe030403000f00cd
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1654t⟩
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  decide +kernel
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 191696677
noncomputable def c1655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30334c3203f80c100c003c000400d
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1655t⟩
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  decide +kernel
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 191728677
noncomputable def c1656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83c33fc8f3233c80fe0f340c1033403c00c03300cf0c32
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1656t⟩
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  decide +kernel
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 191752677
noncomputable def c1657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe0c0c0cd00c003c0304c32
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1657t⟩
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  decide +kernel
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 191776677
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f3c01
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0c0fe03f70fd30cb0fe
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 14399680677
noncomputable def c1659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f80c130cbc32f0f0cfc00c003c30f3cfc
noncomputable def c1659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff33fbcfe0f0ccff
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1659t⟩
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tl.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tr.values = true := by
  decide +kernel
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 447680677
noncomputable def c1660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83c333c8ff203f80c130c803c00c03300cf0f32
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1660t⟩
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  decide +kernel
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 14591680677
noncomputable def c1661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c10c040c13ff3cfc0ff3ffc03f0c3cf0f03f000c00f000f0cfc
noncomputable def c1661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3c303ffcff3ff8cfef3fbc3ef0c8c3e03fbffe
noncomputable def c1661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1661tl c1661tr
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1661t⟩
theorem c1661tl_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tl.values = true := by
  decide +kernel
theorem c1661tr_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tr.values = true := by
  decide +kernel
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1661tl c1661tr (by decide +kernel) c1661tl_closed c1661tr_closed
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 8447680677
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80c130c8cfc00c003c0cf0ffc
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333c3fef0f80fef3fbffe
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 21247680677
noncomputable def c1663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3230f8ffc03043c103f0cfc00c03f000f03fc
noncomputable def c1663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff3ffbffe03f8cfef3f83f3
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1663t⟩
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tl.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tr.values = true := by
  decide +kernel
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 831688677
noncomputable def c1664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcc0fec3fb3f3f3370c1333703c00c003c0304c32
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1664t⟩
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  decide +kernel
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 831696677
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3c3f8c3203f83f333370c1c03400100c003c0307ccd
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 831736677
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc0fe0ff8cf230c8f323fc8ccd030430d0cf00300cc003c0004fcd
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 831776677
noncomputable def c1667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f3c01
noncomputable def c1667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc0fe33f7cfd30cb0fe
noncomputable def c1667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1667tl c1667tr
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1667t⟩
theorem c1667tl_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tl.values = true := by
  decide +kernel
theorem c1667tr_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tr.values = true := by
  decide +kernel
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1667tl c1667tr (by decide +kernel) c1667tl_closed c1667tr_closed
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 15039680677
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0304c32f0c8cfc00c003cf0f3cfc
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33fbcfe0fcfcff
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 15167680677
noncomputable def c1669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf04c32fff03fc3ff00c133f3c3c03f003c00c03f030f3cfc
noncomputable def c1669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3fffffbcfe3ff80fe30fbc3e33f83f3
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1669t⟩
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tl.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tr.values = true := by
  decide +kernel
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 15231680677
noncomputable def c1670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc320304ffcfff03c1f3f00fc33f0c3c00c003cf0f03fc
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffcffefff8cfef0f80fef3f83f3
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1670t⟩
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tl.values = true := by
  decide +kernel
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 2947104677
noncomputable def c1671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c0c3033cf3230c833233c80cd003430d0cf00300cc003c0304032
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1671t⟩
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  decide +kernel
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 2819184677
noncomputable def c1672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f20f0c03d00c003c0304c32
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1672t⟩
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  decide +kernel
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 2947184677
noncomputable def c1673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd00f433d03f433c00c033000f00c1
noncomputable def c1673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c3f23cc80f233c8ff2
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1673t⟩
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tl.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tr.values = true := by
  decide +kernel
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 3459184677
noncomputable def c1674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff403d00c003c030703d
noncomputable def c1674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3cff203c8cf20fc83f3
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1674t⟩
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tl.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tr.values = true := by
  decide +kernel
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 2947192677
noncomputable def c1675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403d0cf433c00c033000f00c1
noncomputable def c1675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033cff230c8f3233c80c3
noncomputable def c1675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1675tl c1675tr
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1675t⟩
theorem c1675tl_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tl.values = true := by
  decide +kernel
theorem c1675tr_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tr.values = true := by
  decide +kernel
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1675tl c1675tr (by decide +kernel) c1675tl_closed c1675tr_closed
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 4236640677
noncomputable def c1676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c320cc8f320cf00c100c033000f0032
noncomputable def c1676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0c30f0c0cf0c380ce0fc8ff200383ce
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1676t⟩
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tl.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tr.values = true := by
  decide +kernel
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 5827088677
noncomputable def c1677t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c03cf000cc30320c3c8000f03304033c003040330000c03030000f000cd
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1677t⟩
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677t.values = true := by
  decide +kernel
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 5827104677
noncomputable def c1678tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c13ccf3f33c00304333c000c03030000f3333c
noncomputable def c1678tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cbc3323c3cb0332c0334303200cc8c332
noncomputable def c1678tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1678tll c1678tlr
noncomputable def c1678trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf3ccfcf3ff3cfccf3033cf0cf3333cc3cf3
noncomputable def c1678trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3fc0cf0033f00cf3033c33cf
noncomputable def c1678tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196623) c1678trl c1678trr
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1678t⟩
theorem c1678tll_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tll.values = true := by
  decide +kernel
theorem c1678tlr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tlr.values = true := by
  decide +kernel
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1678tll c1678tlr (by decide +kernel) c1678tll_closed c1678tlr_closed
theorem c1678trl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678trl.values = true := by
  decide +kernel
theorem c1678trr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678trr.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196623) c1678trl c1678trr (by decide +kernel) c1678trl_closed c1678trr_closed
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 6150240677
noncomputable def c1679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3040fcc3f00c1c3c003c00c303003c303c
noncomputable def c1679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf00cc00f033cc320f073c13f04c0e
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1679t⟩
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tl.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tr.values = true := by
  decide +kernel
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 6153440677
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f3001030403c00c00f0c3c00fc
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033cc0ecf04fc130c8033
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 6185440677
noncomputable def c1681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3040fcc3f3c01c3c003c00c303003c303c
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cc3e00cc00f3f07fc1f3043c1cf04c32
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1681t⟩
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tl.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 6188640677
noncomputable def c1682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c100f00fc00c00f0c3c30fc
noncomputable def c1682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc03c0cfc33c03330cbc3230f800f
noncomputable def c1682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1682tl c1682tr
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1682t⟩
theorem c1682tl_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682tl.values = true := by
  decide +kernel
theorem c1682tr_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682tr.values = true := by
  decide +kernel
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1682tl c1682tr (by decide +kernel) c1682tl_closed c1682tr_closed
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 6191840677
noncomputable def c1683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0cc00ff0f8c3230f80330304cfcf3f003c00c00f003f03c1
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1683t⟩
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  decide +kernel
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 7683040677
noncomputable def c1684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cf3233c8ff20cf00c100c033000f0c32
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1684t⟩
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  decide +kernel
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 8966240677
noncomputable def c1685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc040fcc3f0301c3c003c00c303003c303c
noncomputable def c1685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc3230380cf0f073c103070c13304fc1
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1685t⟩
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tl.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tr.values = true := by
  decide +kernel
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 8969440677
noncomputable def c1686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3301c3f30010c0403c00c00f0c3c00fc
noncomputable def c1686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30c8c0e033f3c103070c10f04fc1
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1686t⟩
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tl.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tr.values = true := by
  decide +kernel
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 9036640677
noncomputable def c1687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070fc0c0730100f303c00c00f0c3c00fc
noncomputable def c1687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc0e330c0cf3f07032c3043c1cf04c32
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1687t⟩
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tl.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tr.values = true := by
  decide +kernel
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 9228640677
noncomputable def c1688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f01c3f0c010c0403cc0f00f000c3030c3c00fc
noncomputable def c1688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf3038cc3c03cfc1c0c83c1c304cc1cf04c32
noncomputable def c1688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1688tl c1688tr
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1688t⟩
theorem c1688tl_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688tl.values = true := by
  decide +kernel
theorem c1688tr_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688tr.values = true := by
  decide +kernel
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1688tl c1688tr (by decide +kernel) c1688tl_closed c1688tr_closed
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 9484640677
noncomputable def c1689tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x301cc043fc03f30fccff33f000f30f000c00f00fc033c
noncomputable def c1689tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc80f230c8332ccc8fc100c83c103070c1cf07032
noncomputable def c1689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1689tll c1689tlr
noncomputable def c1689trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ce3338f0e0c3b30e033800ec03b3f233c83f23fc8c0e
noncomputable def c1689trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf3f0c0cfc33ccc30f0c0c3cf38fcec30f3c3
noncomputable def c1689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1689trl c1689trr
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1689t⟩
theorem c1689tll_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tll.values = true := by
  decide +kernel
theorem c1689tlr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tlr.values = true := by
  decide +kernel
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1689tll c1689tlr (by decide +kernel) c1689tll_closed c1689tlr_closed
theorem c1689trl_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689trl.values = true := by
  decide +kernel
theorem c1689trr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689trr.values = true := by
  decide +kernel
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1689trl c1689trr (by decide +kernel) c1689trl_closed c1689trr_closed
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 9548640677
noncomputable def c1690tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c03f0cfc333000c30300cc00f0
noncomputable def c1690tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0073fc00070fc0cf333c03f03fc
noncomputable def c1690tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c1690tlll c1690tllr
noncomputable def c1690tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf04cc10f040c10c073013c070c1
noncomputable def c1690tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c8f3203c833200cb03230cb332
noncomputable def c1690tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1690tlrl c1690tlrr
noncomputable def c1690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1690tll c1690tlr
noncomputable def c1690trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc38c0e0c3800e0fcb3f23fcb00e
noncomputable def c1690trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cfce000c3ce033b0ce333b3ce
noncomputable def c1690trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1690trll c1690trlr
noncomputable def c1690trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0ccc30f0c0c30c0f3033c0f0c3
noncomputable def c1690trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30f003f00f0c3c0cf
noncomputable def c1690trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c1690trrl c1690trrr
noncomputable def c1690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1690trl c1690trr
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1690t⟩
theorem c1690tlll_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tlll.values = true := by
  decide +kernel
theorem c1690tllr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tllr.values = true := by
  decide +kernel
theorem c1690tll_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c1690tlll c1690tllr (by decide +kernel) c1690tlll_closed c1690tllr_closed
theorem c1690tlrl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tlrl.values = true := by
  decide +kernel
theorem c1690tlrr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tlrr.values = true := by
  decide +kernel
theorem c1690tlr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1690tlrl c1690tlrr (by decide +kernel) c1690tlrl_closed c1690tlrr_closed
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1690tll c1690tlr (by decide +kernel) c1690tll_closed c1690tlr_closed
theorem c1690trll_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trll.values = true := by
  decide +kernel
theorem c1690trlr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trlr.values = true := by
  decide +kernel
theorem c1690trl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1690trll c1690trlr (by decide +kernel) c1690trll_closed c1690trlr_closed
theorem c1690trrl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trrl.values = true := by
  decide +kernel
theorem c1690trrr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trrr.values = true := by
  decide +kernel
theorem c1690trr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c1690trrl c1690trrr (by decide +kernel) c1690trrl_closed c1690trrr_closed
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1690trl c1690trr (by decide +kernel) c1690trl_closed c1690trr_closed
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 10124640677
noncomputable def c1691tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc0fc33f000c00f0c3c003c
noncomputable def c1691tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8fc100cb032c3043c1cc04f0103073c1
noncomputable def c1691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1691tll c1691tlr
noncomputable def c1691trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3b0ce33383cec038c0ecfc8ff200380ce
noncomputable def c1691trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0fcf3f303cf0f333ccff3
noncomputable def c1691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1691trl c1691trr
noncomputable def c1691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1691tl c1691tr
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1691t⟩
theorem c1691tll_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tll.values = true := by
  decide +kernel
theorem c1691tlr_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tlr.values = true := by
  decide +kernel
theorem c1691tl_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1691tll c1691tlr (by decide +kernel) c1691tll_closed c1691tlr_closed
theorem c1691trl_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691trl.values = true := by
  decide +kernel
theorem c1691trr_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691trr.values = true := by
  decide +kernel
theorem c1691tr_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1691trl c1691trr (by decide +kernel) c1691trl_closed c1691trr_closed
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1691tl c1691tr (by decide +kernel) c1691tl_closed c1691tr_closed
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 10188640677
noncomputable def c1692tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc0fc33f000c00f0c3c003c
noncomputable def c1692tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032cf04fc100cb0c1cc04f0103043c1
noncomputable def c1692tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1692tll c1692tlr
noncomputable def c1692trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce33383cecf380ce003b00e303b0ce
noncomputable def c1692trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f3f3c3cccf30fccff3
noncomputable def c1692tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1692trl c1692trr
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1692t⟩
theorem c1692tll_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tll.values = true := by
  decide +kernel
theorem c1692tlr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tlr.values = true := by
  decide +kernel
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1692tll c1692tlr (by decide +kernel) c1692tll_closed c1692tlr_closed
theorem c1692trl_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692trl.values = true := by
  decide +kernel
theorem c1692trr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692trr.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1692trl c1692trr (by decide +kernel) c1692trl_closed c1692trr_closed
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 9039840677
noncomputable def c1693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01c3f0301cc0403c00c00f0c3c00fc
noncomputable def c1693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf303b003033cfc1c3043c1cf04c32
noncomputable def c1693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1693tl c1693tr
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1693t⟩
theorem c1693tl_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tl.values = true := by
  decide +kernel
theorem c1693tr_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tr.values = true := by
  decide +kernel
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1693tl c1693tr (by decide +kernel) c1693tl_closed c1693tr_closed
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 9103840677
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c040010c0730100f00fc00c00f0c3c30fc
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf303b003033cfc1c3043c1cf04c32
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 9167840677
noncomputable def c1695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c1cc04f0103040fcc3f30f000c00f000f0301
noncomputable def c1695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f003030f0c30038c0e3f0403230c8003
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1695t⟩
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tl.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tr.values = true := by
  decide +kernel
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 9231840677
noncomputable def c1696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304301cc04f0100f00fc00c00f0c3c30fc
noncomputable def c1696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf000f003033cc320f073c13f04c0e
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1696t⟩
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tl.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tr.values = true := by
  decide +kernel
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 9423840677
noncomputable def c1697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc040fcc3f0c01c3c003c00c303003c303c
noncomputable def c1697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cc32303b0030f073c103070c13304fc1
noncomputable def c1697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1697tl c1697tr
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1697t⟩
theorem c1697tl_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tl.values = true := by
  decide +kernel
theorem c1697tr_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tr.values = true := by
  decide +kernel
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1697tl c1697tr (by decide +kernel) c1697tl_closed c1697tr_closed
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 9487840677
noncomputable def c1698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003033c3c130c8c0e03f030100c00f000f00c1
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1698t⟩
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  decide +kernel
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 9551840677
noncomputable def c1699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cfc00cc323038c0303040010c0403c00c00f003f03c1
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1699t⟩
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  decide +kernel
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 9743840677
noncomputable def c1700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc040fcc3f0c01c3c003c00c303003c303c
noncomputable def c1700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cc32303b0330f073c103070c13304fc1
noncomputable def c1700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1700tl c1700tr
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1700t⟩
theorem c1700tl_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tl.values = true := by
  decide +kernel
theorem c1700tr_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tr.values = true := by
  decide +kernel
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1700tl c1700tr (by decide +kernel) c1700tl_closed c1700tr_closed
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 9807840677
noncomputable def c1701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01c3f0301cc0403c00c00f0c3c00fc
noncomputable def c1701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf303b033033cfc1c3043c1cf04c32
noncomputable def c1701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1701tl c1701tr
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1701t⟩
theorem c1701tl_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tl.values = true := by
  decide +kernel
theorem c1701tr_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tr.values = true := by
  decide +kernel
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1701tl c1701tr (by decide +kernel) c1701tl_closed c1701tr_closed
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 9871840677
noncomputable def c1702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f010304301cc04f0100f00fc00c00f0c3c30fc
noncomputable def c1702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f03330cfc33ff04c320f073c13f04c0e
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1702t⟩
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tl.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tr.values = true := by
  decide +kernel
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 10063840677
noncomputable def c1703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070fc0c0730100f303c00c00f0c3c00fc
noncomputable def c1703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc0ec0cc0cfcf04fc1c304cc10f04c32
noncomputable def c1703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1703tl c1703tr
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1703t⟩
theorem c1703tl_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tl.values = true := by
  decide +kernel
theorem c1703tr_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tr.values = true := by
  decide +kernel
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1703tl c1703tr (by decide +kernel) c1703tl_closed c1703tr_closed
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 10127840677
noncomputable def c1704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c04301cc073fcc3f03fc300703ccfc003cc3c0030c0c00f00fc00fc
noncomputable def c1704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f00f3f3b033033cc0e30c8cf2cf070c133043c13f04cce
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1704t⟩
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tl.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tr.values = true := by
  decide +kernel
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 10191840677
noncomputable def c1705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c04301cc073fcc3f03fc300703ccfc003cc3c0030c0c00f00fc00fc
noncomputable def c1705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f00fc0cccf3033ccce30c8c0ecf070c133043c13f04fce
noncomputable def c1705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1705tl c1705tr
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1705t⟩
theorem c1705tl_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705tl.values = true := by
  decide +kernel
theorem c1705tr_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705tr.values = true := by
  decide +kernel
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1705tl c1705tr (by decide +kernel) c1705tl_closed c1705tr_closed
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 8998264677
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c040c1c3f0301cc070f000f3c3000c0c3003c00fc
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf00fb03e30fb0cd3334fc10f073c10334c32
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 8998272677
noncomputable def c1707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0730103f30fc30070f000f3c3000c303003c303c
noncomputable def c1707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf30c8c3ec03f3c13f04cc103070c10f04ccd
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1707t⟩
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tl.values = true := by
  decide +kernel
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tr.values = true := by
  decide +kernel
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093
