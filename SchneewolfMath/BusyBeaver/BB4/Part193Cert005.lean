import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c605M : Machine 4 := unpackMachine4 469119277
noncomputable def c605tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33300ccf03333f0cc3c33cf0cffc03f300ccc333300f0c000300c0c33030cf0c33f30
noncomputable def c605tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3d30cf40f3d003c4033103cc4033dccf303ccccf33030cc0fc333f0ccc3333fcc
noncomputable def c605tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c605tll c605tlr
noncomputable def c605trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff200fc8c3f2033c8cf32303c8ccf2330c8cffd300c8ccfd303f40cfd30ff4c332
noncomputable def c605trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc3ccf0c3fc300f0c3cc3cf30c33c333f38ccce30f38cf0e33038c30e303380cc3
noncomputable def c605tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c605trl c605trr
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c605t⟩
theorem c605tll_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tll.values = true := by
  decide +kernel
theorem c605tlr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tlr.values = true := by
  decide +kernel
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c605tll c605tlr (by decide +kernel) c605tll_closed c605tlr_closed
theorem c605trl_closed : every (GhostNGram.checkLocal c605M c605S 2) c605trl.values = true := by
  decide +kernel
theorem c605trr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605trr.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c605trl c605trr (by decide +kernel) c605trl_closed c605trr_closed
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 2) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 533119277
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30cf000c0c303cc0ff0
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f0cecf3b00e0ff43320fcb30e
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 597119277
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3000c303c33b00ecc3b3ce03f4fcc03c4f3000c0c3033303f2
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 725119277
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f2c0380f100c0c3033300fd
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 853119277
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1003f4330cccc3030cc0c033300c000c03030cc0c0030c
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfccf0ce00fcc33f300fc8c00e300c800f2303c830ce
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 2) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 1045119277
noncomputable def c610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c33b3cec0380fd0fcb30e03c4ccc3f30f3000c0c300fc03f1
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  decide +kernel
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 1109119277
noncomputable def c611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf383f3cc383f2c03b0ce0fc4fcc03c4f3000c0c3033300fd
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  decide +kernel
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 1173119277
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce0fcf30e0fcb00ec338fcc03c4f3000c0c3033300fd
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 1237119277
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce0fcf30e0fcb00ec338fcc03c4f3000c0c3033300fd
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 1304199277
noncomputable def c614tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbbae86d1cd0eeb8008734bbae0021cd0eeba1b4734000e000dc50003a1b471400000000601d250000180bbae0000600003d1b4714
noncomputable def c614tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xeeba1b46b9bba4000f2a400380086b9bba20021ae400021b4281bbaf46d1cd2ee880037640000000ca0400051b4281
noncomputable def c614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025374897972) c614tll c614tlr
noncomputable def c614trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xda36878077000040e745c0001038000010da1e75dc000e5740000065382000f46d1ae4eebd1b46b9bbaf46d1ae40003685382
noncomputable def c614trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ee9000050f75dcda36f48077368da5e75dcda36979d77010dbd275dc0436919d7700798ca01dc0436f48077368dbd2
noncomputable def c614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2024808647586) c614trl c614trr
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3224347821753) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x146d10da368d021a00200018000), (unpackWindows 8 3 5 0xbbae775eee95dd175dc03b80038000), c614t⟩
theorem c614tll_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tll.values = true := by
  decide +kernel
theorem c614tlr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tlr.values = true := by
  decide +kernel
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025374897972) c614tll c614tlr (by decide +kernel) c614tll_closed c614tlr_closed
theorem c614trl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614trl.values = true := by
  decide +kernel
theorem c614trr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614trr.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2024808647586) c614trl c614trr (by decide +kernel) c614trl_closed c614trr_closed
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3224347821753) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 2584199277
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x85dc000e07400380086b974140000a040000003281000086c8a040038003714000e86c9c52aea800018000000000602ee38000180742e0001c50eea8008734
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ae8000050fbba0000143eae80005baabba00016ea8077010daca01dc0001038000010d91e85dc0000e0800000653820000d914e09d570000aa2
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016218724437) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x21b2021a00200018000), (unpackWindows 9 3 5 0x3a173bab7742ae842ee755c03b80038000), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 2) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016218724437) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 3864199277
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d05000381d000e0021ae40000003281000086c8a05505000381d000e000dc50003a1b2714000000006020a38000180abaa0000600eea8008734
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaba0000143dd570000aa201dc0436b2a0a8000050f0000d914e08077000040e54140000e09d05000038200000194e08000010d91e
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016218724437) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x21b2021a00200018000), (unpackWindows 9 3 5 0x1dd5aba10541d5700ee7414a8280038000), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 2) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016218724437) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 7704199277
noncomputable def c617tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc333c0c0cc3333f0cc3c33cf0cc030cf3030cc33330330c00030300c33030cf0c33f30
noncomputable def c617tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c43f31cfcc7333100cc4333103cc43c310c0c730310f3333f0c0c33330cccf3333c31
noncomputable def c617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c617tll c617tlr
noncomputable def c617trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc8ccf200fc8c0f230cc8cf32033c8c03230f34cfcd3033730f10f3c73cf133334cc32
noncomputable def c617trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f3f00cfc333f030fc003f0c0fc3c3c03ce03338ccce00338cc0e30c38cf0e30338c3ce
noncomputable def c617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c617trl c617trr
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c617t⟩
theorem c617tll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tll.values = true := by
  decide +kernel
theorem c617tlr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlr.values = true := by
  decide +kernel
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c617tll c617tlr (by decide +kernel) c617tll_closed c617tlr_closed
theorem c617trl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trl.values = true := by
  decide +kernel
theorem c617trr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trr.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c617trl c617trr (by decide +kernel) c617trl_closed c617trr_closed
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 2) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 8984199277
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8660000e9972f8000a9d18660002a74400380086c10000000ca0400021b62817be0002a7472f7800a84c3c3200220d1ef7800a84c000e000e0500000000180cc320000601f0d8000180000e86da052197800a84c
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x330a000050f01e00437369f0a000050f865e054df09ef781537c2cbde054df08f0c81537c27be000036a8000010db1e8660000328800036c5382cbe0000e9b4000006538201e0000103b2f80000daa
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128156310125) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x10db010d001400200018000), (unpackWindows 10 3 5 0xf0cc330cbe0f7c0078432fcbdef7bc0038000), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 2) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128156310125) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 10264199277
noncomputable def c619tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc33300ccf030330ccccc330f0000c33030cf0c33cf0
noncomputable def c619tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303343331cccc400f10f0c73c310f3303031cc0c40331
noncomputable def c619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c619tll c619tlr
noncomputable def c619trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33038ccf200fc8c00e30cc8c0f230f34c032330c80cf2
noncomputable def c619trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ccfc303f030fc033cccce00338c0ce0333b000f
noncomputable def c619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c619trl c619trr
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c619t⟩
theorem c619tll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tll.values = true := by
  decide +kernel
theorem c619tlr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlr.values = true := by
  decide +kernel
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c619tll c619tlr (by decide +kernel) c619tll_closed c619tlr_closed
theorem c619trl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trl.values = true := by
  decide +kernel
theorem c619trr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trr.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c619trl c619trr (by decide +kernel) c619trl_closed c619trr_closed
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 14104199277
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d0b0003b2d85ac000ecb400021b22813baa0021cd00000003281aba0000ecb6aea8000180000e000dc52165800018000000000601d058000180b5960000600003a1b2714
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x85ac000163ed6b000058f01dc0436b2aae8000058f742c000163c077000040e000004364780000065382000e0021ae5d5700038550000d914e09d570000aa2
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3121099062061) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x21b2021a00200018000), (unpackWindows 9 3 5 0x5ad685ace858eead5d0755c03b80038000), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 2) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3121099062061) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 15384199277
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21980003a1d000e0021b040000003281865e02ea1321458000281000086d8a040038003814000e86da05330c80001800000000060330380001807c320002050f0c8008834
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32f80005ceacc28000163df0c97537c2cc2800174b8f0c97537c201e00437368078000040e00000436c7800000653828660000e99619800003820000db14e0a1980000ca2
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2308545685969) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x2e90db010d001000140018000), (unpackWindows 9 3 5 0x3e193c33985219865f001e10cbc0038000), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2308545685969) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 16664199277
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d05800381d000e0021ae40000003281000086c8a05705800381d000e000dc50003a1b2714000000006020b38000180abaa0000600eea8008734
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaba0000163dd570000aa201dc0436b2a0b8000058f0000d914e08077000040e5c160000e09d05800038200000194e08000010d91e
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016218724437) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x21b2021a00200018000), (unpackWindows 9 3 5 0x1dd5aba105c1d5700ee7416b82c0038000), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 2) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016218724437) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 20504199277
noncomputable def c623tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf0303c330f0333c33330000c33030cf0c33f30
noncomputable def c623tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30330cccc33300cccfc0cff0cffc33c0c
noncomputable def c623tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c623tlll c623tllr
noncomputable def c623tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c73fcc0c0c73ccc0c33330cc0f33333cc
noncomputable def c623tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43f31cfcc73331cf0c403310ccc40f31
noncomputable def c623tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c623tlrl c623tlrr
noncomputable def c623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c623tll c623tlr
noncomputable def c623trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3230f34cfcd300c8c0cdccfc43ff1cffc4cccd
noncomputable def c623trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30038c3f233fc8ccf233cc8c0f2033c803f2
noncomputable def c623trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c623trll c623trlr
noncomputable def c623trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f38ccce30f38c0ce30c38cf0e003380cce
noncomputable def c623trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fff0cffc0fff0f3fc00ff0c3fc0cff00ff
noncomputable def c623trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c623trrl c623trrr
noncomputable def c623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c623trl c623trr
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c623t⟩
theorem c623tlll_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tlll.values = true := by
  decide +kernel
theorem c623tllr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tllr.values = true := by
  decide +kernel
theorem c623tll_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c623tlll c623tllr (by decide +kernel) c623tlll_closed c623tllr_closed
theorem c623tlrl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tlrl.values = true := by
  decide +kernel
theorem c623tlrr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tlrr.values = true := by
  decide +kernel
theorem c623tlr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c623tlrl c623tlrr (by decide +kernel) c623tlrl_closed c623tlrr_closed
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c623tll c623tlr (by decide +kernel) c623tll_closed c623tlr_closed
theorem c623trll_closed : every (GhostNGram.checkLocal c623M c623S 2) c623trll.values = true := by
  decide +kernel
theorem c623trlr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623trlr.values = true := by
  decide +kernel
theorem c623trl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c623trll c623trlr (by decide +kernel) c623trll_closed c623trlr_closed
theorem c623trrl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623trrl.values = true := by
  decide +kernel
theorem c623trrr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623trrr.values = true := by
  decide +kernel
theorem c623trr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c623trrl c623trrr (by decide +kernel) c623trrl_closed c623trrr_closed
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c623trl c623trr (by decide +kernel) c623trl_closed c623trr_closed
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 23064199277
noncomputable def c624tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330c0c333300ccf030330ccccc330f0000c33030cf0c33cf0
noncomputable def c624tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c403310ccc73331cc0c43c310f3333ccc0c0c73c31
noncomputable def c624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c624tll c624tlr
noncomputable def c624trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f2300380cf2333c803f2330c8c33233334c3cd300c8c0f2
noncomputable def c624trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33ff0c3fc0cff00ff03338ccce30c3800ce3033b003f
noncomputable def c624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c624trl c624trr
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c624t⟩
theorem c624tll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tll.values = true := by
  decide +kernel
theorem c624tlr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlr.values = true := by
  decide +kernel
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c624tll c624tlr (by decide +kernel) c624tll_closed c624tlr_closed
theorem c624trl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trl.values = true := by
  decide +kernel
theorem c624trr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trr.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c624trl c624trr (by decide +kernel) c624trl_closed c624trr_closed
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 88239277
noncomputable def c625tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c0c0f0cc3c33330000c33030cf0c33f30
noncomputable def c625tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc333c0c0cc333ff030fc333f033fc3300c
noncomputable def c625tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c625tlll c625tllr
noncomputable def c625tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc7333103cc403310f0c73c310ccc43031ccf333fcc0f3333f0c0c33330cccf3333031
noncomputable def c625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c625tll c625tlr
noncomputable def c625trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34c0cd333343ff1003c433f1ccfc73ff1
noncomputable def c625trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc80cf2333c8cf32300c8cc3230cc8c0f2
noncomputable def c625trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c625trll c625trlr
noncomputable def c625trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc0f33030fc0ccfce30f380fce0cc0c0cce00338c0ce30c38cff230038cc0e33c38ccce
noncomputable def c625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c625trl c625trr
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c625t⟩
theorem c625tlll_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tlll.values = true := by
  decide +kernel
theorem c625tllr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tllr.values = true := by
  decide +kernel
theorem c625tll_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c625tlll c625tllr (by decide +kernel) c625tlll_closed c625tllr_closed
theorem c625tlr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tlr.values = true := by
  decide +kernel
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c625tll c625tlr (by decide +kernel) c625tll_closed c625tlr_closed
theorem c625trll_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trll.values = true := by
  decide +kernel
theorem c625trlr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trlr.values = true := by
  decide +kernel
theorem c625trl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c625trll c625trlr (by decide +kernel) c625trll_closed c625trlr_closed
theorem c625trr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trr.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c625trl c625trr (by decide +kernel) c625trl_closed c625trr_closed
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 152239277
noncomputable def c626tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x339ca1747440000000ca05d7c800374401f285d1d10f9ca174744000e85d1c50eeb800872c00000000602eeb8000180000e000dc532eb800872c
noncomputable def c626tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce5c85d2575d77000395d01dc85d2574f97217495d01d885d2324f9621748c9000e00216e5d7c80085b975d8000e32739621748c9
noncomputable def c626tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 35078785) c626tll c626tlr
noncomputable def c626trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf9cae91cb2ce72ba472cb2eb8071cb2000eba472c807cae91cb20000042e879d770000ba20000ba14e08077000040ebe5c0001038eeb8071cb2
noncomputable def c626trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce72ba498ec003ae9263b01f2ba498ecf9cae9263bcbae042e998eeb807263b3e5c042ef4b397010bbd23bae042e99b2eb807263b
noncomputable def c626tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31944915922) c626trl c626trr
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2174021600200018000), (unpackWindows 12 3 5 0xce727ce5d7c80f9cbae775f3971f2e75dc03b80038000), c626t⟩
theorem c626tll_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tll.values = true := by
  decide +kernel
theorem c626tlr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tlr.values = true := by
  decide +kernel
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 35078785) c626tll c626tlr (by decide +kernel) c626tll_closed c626tlr_closed
theorem c626trl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trl.values = true := by
  decide +kernel
theorem c626trr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trr.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31944915922) c626trl c626trr (by decide +kernel) c626trl_closed c626trr_closed
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 2) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 216239277
noncomputable def c627tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330c0c333300ccf030330ccccc330f0000c33030cf0c33cf0
noncomputable def c627tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c403310ccc73331cc0c43c310f3333ccc0c0c73c31
noncomputable def c627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c627tll c627tlr
noncomputable def c627trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc80cf2333c803f2330c8c33233334c3cd300c8c0f2
noncomputable def c627trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc0c3303ccc0c3f03303380cce33038c30e00338ccce
noncomputable def c627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c627trl c627trr
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0xcc3300), c627t⟩
theorem c627tll_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tll.values = true := by
  decide +kernel
theorem c627tlr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tlr.values = true := by
  decide +kernel
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c627tll c627tlr (by decide +kernel) c627tll_closed c627tlr_closed
theorem c627trl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627trl.values = true := by
  decide +kernel
theorem c627trr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627trr.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c627trl c627trr (by decide +kernel) c627trl_closed c627trr_closed
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 408239277
noncomputable def c628tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1d56103521d49d40d61f201d274000a48f0749d6082923c0001c0003485000076080d2140000000000c01d49d0000030000000d6080c00000728f69214
noncomputable def c628tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x49d48000361d400006103581d0001c000a3d24000760828f49000000003140400006080c50149684d61f558001d20d84167400749f61059d0000028f68501
noncomputable def c628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 322848396727648) c628tll c628tlr
noncomputable def c628trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x49d48000074a801d235820a0e00000028f6878000020a3da1e0000080c51c0800003da147021d25800d56214749661f558850000000c51c0801d200000a0e
noncomputable def c628trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1d27d56105b1d27400d8412c749d61f6104b007483558416c01d220a3dd6a1d25800d88508749661f6214200748028f75a8000040d60803
noncomputable def c628tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 324709015231786) c628trl c628trr
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 324709015607413) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 6 0xd61f28f6987d87d560355840d6000d861f5400d555840828f00a3d840d60828000a3582182030000c0000), (unpackWindows 6 3 6 0x1d274749649d4801d20001c0000), c628t⟩
theorem c628tll_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tll.values = true := by
  decide +kernel
theorem c628tlr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tlr.values = true := by
  decide +kernel
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 322848396727648) c628tll c628tlr (by decide +kernel) c628tll_closed c628tlr_closed
theorem c628trl_closed : every (GhostNGram.checkLocal c628M c628S 2) c628trl.values = true := by
  decide +kernel
theorem c628trr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628trr.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 324709015231786) c628trl c628trr (by decide +kernel) c628trl_closed c628trr_closed
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 2) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 324709015607413) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 472239277
noncomputable def c629tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc330f0cf3c33330000c33030cf0c33f30
noncomputable def c629tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc33330c0fc333c0c0c033300c0f030330c
noncomputable def c629tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c629tlll c629tllr
noncomputable def c629tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c400310c0c733cccc3303ccccf3333fcc
noncomputable def c629tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x373f31003c73331cf0c403310ccc43f31
noncomputable def c629tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c629tlrl c629tlrr
noncomputable def c629tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c629tll c629tlr
noncomputable def c629trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c8cfcd300c8cccd03034cc0d30334c3cd
noncomputable def c629trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc803f230fc80cf233cc800f2303c8ccf2
noncomputable def c629trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c629trll c629trlr
noncomputable def c629trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc0f33030fc0f30030000c30030cc0cc3ce03338ccce00338cc0e30c38cf0e30338cfce
noncomputable def c629tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c629trl c629trr
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c629t⟩
theorem c629tlll_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tlll.values = true := by
  decide +kernel
theorem c629tllr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tllr.values = true := by
  decide +kernel
theorem c629tll_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c629tlll c629tllr (by decide +kernel) c629tlll_closed c629tllr_closed
theorem c629tlrl_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tlrl.values = true := by
  decide +kernel
theorem c629tlrr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tlrr.values = true := by
  decide +kernel
theorem c629tlr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c629tlrl c629tlrr (by decide +kernel) c629tlrl_closed c629tlrr_closed
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c629tll c629tlr (by decide +kernel) c629tll_closed c629tlr_closed
theorem c629trll_closed : every (GhostNGram.checkLocal c629M c629S 2) c629trll.values = true := by
  decide +kernel
theorem c629trlr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629trlr.values = true := by
  decide +kernel
theorem c629trl_closed : every (GhostNGram.checkLocal c629M c629S 2) c629trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c629trll c629trlr (by decide +kernel) c629trll_closed c629trlr_closed
theorem c629trr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629trr.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c629trl c629trr (by decide +kernel) c629trl_closed c629trr_closed
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 2) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 536239277
noncomputable def c630tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc30330cccc303c0c0c033300ccf03333f0cc3c33cf0cccc00030cc0c33c30cfcc33ff0
noncomputable def c630tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f310ccc73331cf0c730310f0c40331000c733cccff303ccc0c33330cccf3303031
noncomputable def c630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c630tll c630tlr
noncomputable def c630trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f2333c803f2303c8cf32003c80cf2330c8cfcd300c8cccd003c4c0cd30f34c332
noncomputable def c630trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f03ccc0c3f0333f38ccce30f38330330338cf0e00338cc0e300380c0e30c380cce
noncomputable def c630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c630trl c630trr
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c630t⟩
theorem c630tll_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tll.values = true := by
  decide +kernel
theorem c630tlr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tlr.values = true := by
  decide +kernel
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c630tll c630tlr (by decide +kernel) c630tll_closed c630tlr_closed
theorem c630trl_closed : every (GhostNGram.checkLocal c630M c630S 2) c630trl.values = true := by
  decide +kernel
theorem c630trr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630trr.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c630trl c630trr (by decide +kernel) c630trl_closed c630trr_closed
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 2) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 792239277
noncomputable def c631tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0cc3c33cf0ccfc33330000c33030cf0c33f30
noncomputable def c631tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccc0c33330cc0f3303f0ccf030330cccc333f0c
noncomputable def c631tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c631tlll c631tllr
noncomputable def c631tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33100cc43331cccc43c31cff303031cc0c73c31
noncomputable def c631tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30d3cfc4fff100c34f0f1cfcc4ff31003c4fcf1
noncomputable def c631tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c631tlrl c631tlrr
noncomputable def c631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c631tll c631tlr
noncomputable def c631trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf32300c8cc3230cc8c3cd33c34c0cd33334cfcd
noncomputable def c631trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0e30038cc0e30c38c3f2033c8ccf200fc8cff2
noncomputable def c631trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c631trll c631trlr
noncomputable def c631trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfce30f3833ceccf383cce303380cce3333b3cce
noncomputable def c631trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccf33330fccf3c33cff380c330f0cc3333
noncomputable def c631trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c631trrl c631trrr
noncomputable def c631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c631trl c631trr
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c631t⟩
theorem c631tlll_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tlll.values = true := by
  decide +kernel
theorem c631tllr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tllr.values = true := by
  decide +kernel
theorem c631tll_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c631tlll c631tllr (by decide +kernel) c631tlll_closed c631tllr_closed
theorem c631tlrl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tlrl.values = true := by
  decide +kernel
theorem c631tlrr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tlrr.values = true := by
  decide +kernel
theorem c631tlr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c631tlrl c631tlrr (by decide +kernel) c631tlrl_closed c631tlrr_closed
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c631tll c631tlr (by decide +kernel) c631tll_closed c631tlr_closed
theorem c631trll_closed : every (GhostNGram.checkLocal c631M c631S 2) c631trll.values = true := by
  decide +kernel
theorem c631trlr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631trlr.values = true := by
  decide +kernel
theorem c631trl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c631trll c631trlr (by decide +kernel) c631trll_closed c631trlr_closed
theorem c631trrl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631trrl.values = true := by
  decide +kernel
theorem c631trrr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631trrr.values = true := by
  decide +kernel
theorem c631trr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c631trrl c631trrr (by decide +kernel) c631trrl_closed c631trrr_closed
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c631trl c631trr (by decide +kernel) c631trl_closed c631trr_closed
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 2) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 856239277
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7cd0000e874003800a6c13c32002a0d000000032810000a6d8a072f9800040c000e000e05330c80001800000000060268380001809be60001030003a9b6814
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcbe601d1e8cf0c80747c3865e000e748078014dcda9be601d1e8c000014db1e866000032a800036c53827cd00000e08000006538201e00001439f3780039d2
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2308544936549) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x29b6029a00280018000), (unpackWindows 10 3 5 0xf0ce5f39be70cc0078432f7cdef9a00038000), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 2) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2308544936549) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 1048239277
noncomputable def c633tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x370d80739d8dc36000e761b0d80739d8000f3b3e8d0076cedc82c3c373b720b1b0d80039d801da3b720b0003f1788143c3600220b000380038140000000060370d8000180000e85e2050f0d8edc82c
noncomputable def c633tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x86e0000edb4ed80073b6d000f3b7174400380085c101e03b717440784edc5d1000085e0a040784ecfa6c0000000ca0770dce739d8dc3639ce761b0dce739d801e03b3e9b00007178281
noncomputable def c633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1859064904152) c633tll c633tlr
noncomputable def c633trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3c2839db8f807a4e76e3e3c2801db8f80005b8bc1e86e0000368807a0e76e3e01e0000103800000653820000bc14e08ed84e73b6d3b6039cedb61b80e73b6d86e139cedb4000010bc1e
noncomputable def c633trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1db39d9f0cf0dce767c301da39d9f0e1b84e76df23c3601d9f0cf0d8e767c386e039db7ca1b80076df23b6039db7c80785b8bde2000f6e2db08078010bde23b6001db7c8ed84e76df2
noncomputable def c633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033558781502) c633trl c633trr
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2317135330157) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x13b7076e717842f139d873b00769ce639cc039db8b021600200018000), (unpackWindows 7 3 5 0x786e1b81db001e003b40038000), c633t⟩
theorem c633tll_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tll.values = true := by
  decide +kernel
theorem c633tlr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tlr.values = true := by
  decide +kernel
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1859064904152) c633tll c633tlr (by decide +kernel) c633tll_closed c633tlr_closed
theorem c633trl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633trl.values = true := by
  decide +kernel
theorem c633trr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633trr.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033558781502) c633trl c633trr (by decide +kernel) c633trl_closed c633trr_closed
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2317135330157) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 1112239277
noncomputable def c634tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0cccc303f0ccf0333ff0cc030330ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c634tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf10fcc73f310ccc73c3100cc73331cc0c73fcc0c0c73ccccc3303cccccf303c31
noncomputable def c634tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c634tll c634tlr
noncomputable def c634trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff200fc8c3f2033c8cf32303c8ccf2330c8cfcd300c8cccd303340ccd30f34c332
noncomputable def c634trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f330cccccfce00ccf333333338c0ce03338cf0e33038c30e00338c3ce
noncomputable def c634tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c634trl c634trr
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c634t⟩
theorem c634tll_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tll.values = true := by
  decide +kernel
theorem c634tlr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tlr.values = true := by
  decide +kernel
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c634tll c634tlr (by decide +kernel) c634tll_closed c634tlr_closed
theorem c634trl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634trl.values = true := by
  decide +kernel
theorem c634trr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634trr.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c634trl c634trr (by decide +kernel) c634trl_closed c634trr_closed
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 2) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 1176239277
noncomputable def c635tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc303f0ccf0333ff0cc030330ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c635tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccc43f3100cc43c31cf0c433310c0c733cccff303ccc0c33330cccf3333031
noncomputable def c635tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c635tll c635tlr
noncomputable def c635trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc8c3f2033c8cf32303c8ccf2330c8cfcd300c8cccd003c4c0cd30f34c332
noncomputable def c635trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f330ccccc3ce33f3b33330333800ce30338c30e30038cc0e33c38ccce
noncomputable def c635tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c635trl c635trr
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c635t⟩
theorem c635tll_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tll.values = true := by
  decide +kernel
theorem c635tlr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlr.values = true := by
  decide +kernel
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c635tll c635tlr (by decide +kernel) c635tll_closed c635tlr_closed
theorem c635trl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trl.values = true := by
  decide +kernel
theorem c635trr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trr.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c635trl c635trr (by decide +kernel) c635trl_closed c635trr_closed
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 1304279277
noncomputable def c636tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbbae86d1cd0eebc1b4734bbae3cc1cd2eeb80087343bae3cc1cd0eeba1b4734000f46d1c50003a1b4714000f06d1c52eeb800018000000000601d350000180000e000dc50eeb8008734
noncomputable def c636tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe86d1ae4eeba1b46b93bae3cc1ae4eeb80086b9bbae0021ae6eeb8f306b9bba6000f2a400021b4281000146d0a06eeb80037643baf46d1cd2eebd1b47340000000ca0400380086b9
noncomputable def c636tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3224381376308) c636tll c636tlr
noncomputable def c636trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xda36879d770000ba275dc0001038000368538201dc0001038000010da1e75dc000e774eebd1b46b9bbaf46d1ae6eebc1b46b9000f06d1ae4eebc1b46b9000f46d1ae40000065382
noncomputable def c636trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x75dcda3697aee9800050f75dd9836979d77010da5e01dd9836978077368da5e75dcda36f49d77660dbd201dcda36f49d77010dbd275dc01e6138077010dbd201dd9836f48077010da5e
noncomputable def c636tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2024809143234) c636trl c636trr
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3224347821753) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1e68da41b443683cc1b46e60d021a00200018000), (unpackWindows 7 3 5 0x1775ceebddd375dc03b80038000), c636t⟩
theorem c636tll_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tll.values = true := by
  decide +kernel
theorem c636tlr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tlr.values = true := by
  decide +kernel
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3224381376308) c636tll c636tlr (by decide +kernel) c636tll_closed c636tlr_closed
theorem c636trl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trl.values = true := by
  decide +kernel
theorem c636trr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trr.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2024809143234) c636trl c636trr (by decide +kernel) c636trl_closed c636trr_closed
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 2) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3224347821753) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 2584279277
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ddc000e27400380086b974540000a040000003281000086c8a040038003714000e86c9c52aea800018000000000602ee38000180746e0001c50eea8008734
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ae8800050fbba2000143eae88005baabba20016ea8077010daca01dc0001038000010d91e8ddc0000e0800000653820000d914e09d570000aa2
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016218724565) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x21b2021a00200018000), (unpackWindows 9 3 5 0x3a373bab7746ae8c6ee755c03b80038000), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016218724565) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 3864279277
noncomputable def c638tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc33300ccf030330ccccc330f0000c33030cf0c33cf0
noncomputable def c638tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f43331cccc400f10f0c73c310f3303031cc0c40331
noncomputable def c638tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c638tll c638tlr
noncomputable def c638trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33038ccf200fc8c00e30cc8c0f230ff4c032330c80cf2
noncomputable def c638trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccfcf03f330fcc33cccce00338c0ce0333b300f
noncomputable def c638tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c638trl c638trr
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c638t⟩
theorem c638tll_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tll.values = true := by
  decide +kernel
theorem c638tlr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tlr.values = true := by
  decide +kernel
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c638tll c638tlr (by decide +kernel) c638tll_closed c638tlr_closed
theorem c638trl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638trl.values = true := by
  decide +kernel
theorem c638trr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638trr.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c638trl c638trr (by decide +kernel) c638trl_closed c638trr_closed
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
