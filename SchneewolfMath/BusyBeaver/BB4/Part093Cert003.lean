import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c344M : Machine 4 := unpackMachine4 15309440677
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcf3c0cccf30ffc0c13008cfc00c003cf3f3c0e
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 15315840677
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccf3f03b033f3ccc02f3f00c1f0f003000f0c3c33f3c02
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 15322240677
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc03f303fcc00f3000ccc0330c3cc300e0c008000e003040030000f030fc00008f00e
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 2) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 15335040677
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c1c0f0cfc00c303000f3cfc
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccf3300bc3ec0cfcf3
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 15338240677
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3fff0080c13008cfc00c003cf3f3c3e
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 15341440677
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0304c02f008cfc00c003cf0f3cfc
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cccf3f3cfcff
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 15347840677
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fb03333cc0c100c003c33f0c02
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 15354240677
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0bc3e0304c02f00bcfc3ff0c3c00c003c33f3ffc
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcf303fc3fffffb033f3f83fe3ff8cf3
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 15357440677
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080c13008cfc00c003cf0f3cfc
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccffc0cccf3f3cfcff
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 16576648677
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffcc02c0cccf303070c100c003cc0f0ccd
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 16576656677
noncomputable def c354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff300b03333cf0c1c03400100c003c0304ccd
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c354t⟩
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  decide +kernel
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 16576672677
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0fc3ffc0ccccd3008cf3c304c01030403c00c3030c0f0cc1
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 16576688677
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1ccf0c01030703c00c303000f033c
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03f0fff0333334c023308cf3
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 16576696677
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330430c1cc3073c01030043c0100304c33c300f0033c30cc00030300c00330000f33001
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3ff300fc03ff0c3cf30c2300cf30f3cc00b30cd0c008c30dcf304030d0c33430c2
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 2) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 16576712677
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff0cff03333cf33f33370c1330703c00c003c0304c02
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 16576728677
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3ff3008cfdf3f7c3c00c003c0307c02
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 16576736677
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f70c13307cc1c0f3c0100c303000f00c1
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccf3f3f4c02c0cfcf3
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 16576752677
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70c13307cc1c0f3c0100c303000f00c1
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffcf3300b03333cfc3f
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 17891840677
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3ff33f8c02f00bc3c00c003c0307cfe
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 21706240677
noncomputable def c363tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa528000289976a0000a26a5280000c080004daf20101160000c0ad4a00003020000000c804002262d5bc000939b56f0000262d79000000000600002000058c000139b5e4000045af201
noncomputable def c363tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa52919ce93ad4a4673a4e5da898ce93a94a2633a4eb52898ce9388bb2633a4eb52804c69388bb0009a46a52804c693a94a0009a46011719cecd8045ce73b36b528002691976a0131a4e
noncomputable def c363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18657516342) c363tll c363tlr
noncomputable def c363trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa52804c674ed4a01319d3000804c5abe94a000989bb528002626c0024e736afa50c000120c8bb4e73a4e22cc000120ed4a4e73a4e22ed19ce93a94a4e73a4e5da939ce938045800989b
noncomputable def c363trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11719ce76c045ce739db5da939ce74e94a4e739d3b52939ce74c8bb4e739d35da919ce74e94a46739d3b52919ce74d76a26339d3a52898ce74ed4a26339d322ec98ce74c8bb46739d3
noncomputable def c363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1609003375059) c363trl c363trr
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1609075997262) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9ce719cd31981319cda98b40048000), (unpackWindows 7 3 5 0x45d976a5a94a528022c0020000), c363t⟩
theorem c363tll_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tll.values = true := by
  decide +kernel
theorem c363tlr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tlr.values = true := by
  decide +kernel
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18657516342) c363tll c363tlr (by decide +kernel) c363tll_closed c363tlr_closed
theorem c363trl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363trl.values = true := by
  decide +kernel
theorem c363trr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363trr.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1609003375059) c363trl c363trr (by decide +kernel) c363trl_closed c363trr_closed
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1609075997262) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 21722240677
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30e03c380fc10c0080c0200ff00ffc000c00ff0000f000c1
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff300ffc30f3033cc03f3300cc03330f33833ce0ff380f33
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 2) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 21725440677
noncomputable def c365tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff000fc033f003fc03fc0003c000c000f0033c00c3c
noncomputable def c365tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc38300e0f038330e0f008330200f040fc10c0083f02
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c365tll c365tlr
noncomputable def c365trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333cccf33303cc30f3300cccc330f33833ce0ff38c333
noncomputable def c365trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc033f03cfc03ff0ffcc003f30fcc33f333fcc0c3f
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c365t⟩
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tll.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tlr.values = true := by
  decide +kernel
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trl.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trr.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 21738240677
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00bffc03043c103f03fc00c03f000f0ffc
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccf3f3cc3ff3ffbffef0f8cfef3fb033
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 21741440677
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3e0f07ffc0304c020ff0cfcf3f003c00c03f003f0ffc
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffc3333cfffef3f8ffec0cfcf3
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 21747840677
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3ff3ff8c3e33fb0330f043fc030403c00c03f003f0c02
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 21754240677
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203043c130080fc00c03f000f03fc
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccf303fcffe03f8cfe0ffb033
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 21757440677
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33cc0ff3ff8c3e33fb0330f043fc030403c00c03f003f0c02
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 22979840677
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c133043fccff00c1c0f00fc00c303000f30fc
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03333cc3ff3038ccecf04fc13008fce
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 22986240677
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc038c020038002cf04fc1c00b0c1cff00c1c3f003000f00fc0ff03c1
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffcff30ffc3f3c3cccf3cfcf0333f380330f380cec338ccecf380f3
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 22989440677
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f073fc03070c103f30fc00c003cc0f03fc
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffccf3c0ff0ff3338fce3f04c02303b033
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 22995840677
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc10f040c10ff33fcc30733c03f303c00c003c0cf30fc
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff03fc0cccf3c3fcc0e3338cc23f04c023f08fce
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 23002240677
noncomputable def c375tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3070fc0ff33fc0cf333c00c003cc0f00fc
noncomputable def c375tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x38f023308fc2000b0020f073c13f04c02
noncomputable def c375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c375tll c375tlr
noncomputable def c375trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc033c0cc3333c38cce303830ecc38fce
noncomputable def c375trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff33fc3fc3ffcfccff3c3cccf30fcf03f
noncomputable def c375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c375trl c375trr
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c375t⟩
theorem c375tll_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tll.values = true := by
  decide +kernel
theorem c375tlr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tlr.values = true := by
  decide +kernel
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c375tll c375tlr (by decide +kernel) c375tll_closed c375tlr_closed
theorem c375trl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375trl.values = true := by
  decide +kernel
theorem c375trr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375trr.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c375trl c375trr (by decide +kernel) c375trl_closed c375trr_closed
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 23005440677
noncomputable def c376tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc03f30fc0ff033c00c003cc0f333c
noncomputable def c376tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3308c023c0b3c1c304cc10f04fc1
noncomputable def c376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c376tll c376tlr
noncomputable def c376trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf333c3ccfce3038f0e333b033
noncomputable def c376trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc33f3fcc03fc0ff33f
noncomputable def c376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c376trl c376trr
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c376t⟩
theorem c376tll_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tll.values = true := by
  decide +kernel
theorem c376tlr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tlr.values = true := by
  decide +kernel
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c376tll c376tlr (by decide +kernel) c376tll_closed c376tlr_closed
theorem c376trl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376trl.values = true := by
  decide +kernel
theorem c376trr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376trr.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c376trl c376trr (by decide +kernel) c376trl_closed c376trr_closed
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 23027840677
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf30ffcffe30f8cfec0cc0c10f040fc00c003c0ff0c02
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 23034240677
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf083c130083fc00c003c03f00c1
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccf303fcffe03f8cfe0ffb033
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 23037440677
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ffc0cccfe3ff8cf330080c10f040fc00c003c0ff0c3e
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 24256640677
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc0cccf303fcc0200c003c03043c2
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 1028352677
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1c0f00fcc3f30f000c303003c003c
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c034c023038fc133043c1cf0400d
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 1031552677
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3070fcc00403c00c00f0c3c00fc
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc02303800d0f073c13f0700d
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 1034752677
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3040fcc3f0c01c3c003c00c303003c303c
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0023008c0e3f0400d33043c1cf0700d
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 1063552677
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3040fcc3f3c01c3c003c00c303003c303c
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf00d3008c3e3f07fc1f3043c1cf0400d
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 1069952677
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc3330f800d300bc3e0304cfcf3f003c00c00f003f03c1
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 1159552677
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0103070010c0730100f00fc00c00f0c3c30fc
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0c2c308c0e003700d0f073c13f04c02
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 1191552677
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc040c1cc07c010c04f0103f003cc0f00f000c3030c3c30fc
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e00cc0c2c034c02c308fc1ff043c13307cc1cf0400d
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 769192677
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307c01030703c00c303000f0c01
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330ccc02f30400dc034033
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 1028392677
noncomputable def c389tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf33f000f303c03c30f000c3030ccc0cf0
noncomputable def c389tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f073fc03f30fc0ff00c1
noncomputable def c389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c389tll c389tlr
noncomputable def c389trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08c023c08cc2cc343cd003700d0c373cd
noncomputable def c389trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cc333cccc0333c38cce3f3b033
noncomputable def c389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c389trl c389trr
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c389t⟩
theorem c389tll_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tll.values = true := by
  decide +kernel
theorem c389tlr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tlr.values = true := by
  decide +kernel
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c389tll c389tlr (by decide +kernel) c389tll_closed c389tlr_closed
theorem c389trl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389trl.values = true := by
  decide +kernel
theorem c389trr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389trr.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c389trl c389trr (by decide +kernel) c389trl_closed c389trr_closed
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 1031592677
noncomputable def c390tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f003c0cf00fcc3c0cf000c033003c03f0
noncomputable def c390tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd0f073c13f040c1cff3001cc070c1
noncomputable def c390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c390tll c390tlr
noncomputable def c390trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc23008f0233083cd0c3730dc3373cd
noncomputable def c390trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cc333cccc0333c38cce3f3b033
noncomputable def c390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c390trl c390trr
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c390t⟩
theorem c390tll_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tll.values = true := by
  decide +kernel
theorem c390tlr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tlr.values = true := by
  decide +kernel
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c390tll c390tlr (by decide +kernel) c390tll_closed c390tlr_closed
theorem c390trl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390trl.values = true := by
  decide +kernel
theorem c390trr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390trr.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c390trl c390trr (by decide +kernel) c390trl_closed c390trr_closed
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 1034792677
noncomputable def c391tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff00fcc3f033c00f303cccf03f0c3c0cf0ccc0030c0c033003c33f0
noncomputable def c391tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d003700dcf04cc10f04fc103073013c04c0100070010c070c1
noncomputable def c391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c391tll c391tlr
noncomputable def c391trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc038fc200383c2c308cc2cf08f020c0b302c0083cdcf3400230080c2
noncomputable def c391trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330ccf333c0ccfce00ccc330f3b0ce3338f0e0c3b30e033b3ce
noncomputable def c391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c391trl c391trr
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c391t⟩
theorem c391tll_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tll.values = true := by
  decide +kernel
theorem c391tlr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tlr.values = true := by
  decide +kernel
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c391tll c391tlr (by decide +kernel) c391tll_closed c391tlr_closed
theorem c391trl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391trl.values = true := by
  decide +kernel
theorem c391trr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391trr.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c391trl c391trr (by decide +kernel) c391trl_closed c391trr_closed
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 1037992677
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0400fc033f000c1033c03ff0000c000f00c3c0003c
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fccc03303cccc3f30c0383f0e00f340fcd0c0080033
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 1063592677
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc00400c13c3f3f0fc3c007c03c003f000f0000c3c030000f030fc
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cff0333c0fbf03e000cc3002cc008000dfc30403c1f0034303e
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 1069992677
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc3330f800d300bc3e0304cfcf3f003c00c00f003f03c1
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 1156392677
noncomputable def c395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c00f303c0cf00f000c3030ccc30f0
noncomputable def c395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf070c13304f01c3f0301cc040c1
noncomputable def c395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c395tll c395tlr
noncomputable def c395trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x308c023c0830d3f0400dc03730d
noncomputable def c395trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0cc0ce3308c0e3c3b0ce
noncomputable def c395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c395trl c395trr
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c395t⟩
theorem c395tll_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tll.values = true := by
  decide +kernel
theorem c395tlr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tlr.values = true := by
  decide +kernel
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c395tll c395tlr (by decide +kernel) c395tll_closed c395tlr_closed
theorem c395trl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395trl.values = true := by
  decide +kernel
theorem c395trr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395trr.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c395trl c395trr (by decide +kernel) c395trl_closed c395trr_closed
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 1159592677
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf070c10f04f010c0730103070fc0cf00fcc3c00300cc00f000f3001
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc033c0cc0ce3038f0ec33b0c23c080c2cc3400dc03430d3008cc2
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 1162792677
noncomputable def c397tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333c03f003cc0f033cccc00f000c30300cc30f0
noncomputable def c397tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf040c1c304cc10c0730100070013004f01
noncomputable def c397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c397tll c397tlr
noncomputable def c397trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf020308c020c0b302cc34002003700d0c37002
noncomputable def c397trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0ce00cf0330c38f0e330800e30380ce
noncomputable def c397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c397trl c397trr
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c397t⟩
theorem c397tll_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tll.values = true := by
  decide +kernel
theorem c397tlr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tlr.values = true := by
  decide +kernel
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c397tll c397tlr (by decide +kernel) c397tll_closed c397tlr_closed
theorem c397trl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397trl.values = true := by
  decide +kernel
theorem c397trr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397trr.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c397trl c397trr (by decide +kernel) c397trl_closed c397trr_closed
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 1165992677
noncomputable def c398tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1003f00cfc00c04003c000c000f0033c00c3c
noncomputable def c398tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc083c020cc080f0d000340c0d00c343002
noncomputable def c398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c398tll c398tlr
noncomputable def c398trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f038330e0fc383fc20c3083cc20cf08300e
noncomputable def c398trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fccccf330fcccf33030cccc3330cccc0f3
noncomputable def c398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c398trl c398trr
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c398t⟩
theorem c398tll_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tll.values = true := by
  decide +kernel
theorem c398tlr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tlr.values = true := by
  decide +kernel
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c398tll c398tlr (by decide +kernel) c398tll_closed c398tlr_closed
theorem c398trl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trl.values = true := by
  decide +kernel
theorem c398trr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trr.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c398trl c398trr (by decide +kernel) c398trl_closed c398trr_closed
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 574032677
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02030403d0cf433c00c033000f0001
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cf03030c33e3c08cc200f8c03
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 8897232677
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300803d0cf433c00c033000f00c1
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cf333308fc230cccf3
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 11457232677
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02030403d0cf433c00c033000f0001
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3033cc333c08cc23f08f33
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 78048677
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30700c1003f300fc303f0c0f0000f000f0000c30030c03c3003c
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300e3000f003d0c008300e0cf0733c100f0703c130f04003d
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 142048677
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc1c030700fc303f30001303c0003c000c000f0c03c000fc
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000c30020c03b300eccf04003dc0f04c3c10cf07003d
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 2) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 206048677
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1c0304c0fc003f300fc30004c0f0000f000f0000c30030c03c3003c
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc038c003c000830020c03b33c1000f4c3c100f0703c10cf07003d
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 270048677
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c100f0700fc303f000c1303c0003c000c000f0c03c000fc
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300033000c300ecc0380003000f7003d30f0433c1ccf043002
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 526048677
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c03d3008c0e03f00c100c00f000f03c1
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 910048677
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf033fc0ccc0330c008300ecc0cc00c100f04003c000c000f0003f0003d
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 1166048677
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33d03cf400c100f04003d000f000fc000c000f0033c00cfc
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f333fccc033303ccccf30c038330e0c30833c20ff083f0e
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 2) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 174048677
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf000400c1003f300fcf03f3c0f0000f000f0000c30030c03c3003c
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303e3c00f003d0c008303ef0f04f3c1f030403c1c0f04003d
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 302048677
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c100f0700fcf03f000c1f03c0003c000c000f0c03c000fc
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0033c00f303e0000f0003c00f43002f0f04f3c1000f4303e
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 430048677
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef00cc0200f4c3df0080fc030403c00c00f030f03c1
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 494048677
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef00c03d30f4c0203f00c100c00f000f03c1
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 558048677
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c03d3008c3e03f00c100c00f000f03c1
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 878048677
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3ef0f8c0230f7c3df0083c1f3f00c103f003003c003c33f003d
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 942048677
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc03d3008c3e03f00c100c00f000f03c1
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 1070048677
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0ccc020f0403d30f8cfcf3f003c00c00f003f00c1
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 78064677
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1c3043c13c04301cc040c103f003c0cf00f000c0330c3c30fc
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c33c38cc2303b0030308c023c0833d00f703dccf70c2
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 142064677
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c103070c1cc040010c04f0103f003c0cf00f000c0330c3c30fc
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00f303303b0c23308f0e3c0b33d300b03d3f0403d0cf40c2
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 206064677
noncomputable def c419tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x10cf00fcc3f30f000c033003c003c
noncomputable def c419tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0f073c13f040c10c073013c070c1
noncomputable def c419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c419tll c419tlr
noncomputable def c419trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc23c080c2c308c020cf733d0008302
noncomputable def c419trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c30c0f303030c003303830e3c3b003
noncomputable def c419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c419trl c419trr
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c419t⟩
theorem c419tll_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tll.values = true := by
  decide +kernel
theorem c419tlr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tlr.values = true := by
  decide +kernel
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c419tll c419tlr (by decide +kernel) c419tll_closed c419tlr_closed
theorem c419trl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419trl.values = true := by
  decide +kernel
theorem c419trr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419trr.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c419trl c419trr (by decide +kernel) c419trl_closed c419trr_closed
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 270064677
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300c1ccc0400c130c040301c0c043301c03f0003c003f300f0000c000f0303c0c0fc
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0030000f00030c03b00c23030b300e0c008003dc00f433c1c0f04c3c1ccf0400c2
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 462064677
noncomputable def c421tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf003cc0f00f000c3030ccc30f0
noncomputable def c421tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430103f30fc3007301
noncomputable def c421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c421tll c421tlr
noncomputable def c421trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300833dccf403d0f073c13f0703d
noncomputable def c421trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003cc0cc0e030b0c23308f0e
noncomputable def c421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c421trl c421trr
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c421t⟩
theorem c421tll_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tll.values = true := by
  decide +kernel
theorem c421tlr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tlr.values = true := by
  decide +kernel
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c421tll c421tlr (by decide +kernel) c421tll_closed c421tlr_closed
theorem c421trl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421trl.values = true := by
  decide +kernel
theorem c421trr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421trr.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c421trl c421trr (by decide +kernel) c421trl_closed c421trr_closed
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 526064677
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b00300f4c020308301030403c00c00f003f03c1
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 846064677
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c103073013c070c1c3f033c03f30f000c00f000f0301
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf0f33c38cc2303b0330308c023c0833d00f703dccf70c2
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 910064677
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f033cc0ccf0330c038300200308c03300f04030100304003c000c000f0003f0003d
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 2) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 1102064677
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf070c13304f010c0730103040fc0cf333c00f003003c30f0c0f30fc
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cf333303b0c23308f0e3c0b33d300b03d3f0403d0cf40c2
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 1166064677
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3d0c008003d0030403c100cf400fc033f00cf0000c000f0000f00301
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcccff3300ccc0f3333cc300e0cc3833c20c3080cc20ff083f0e
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 2) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 15390064677
noncomputable def c427tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf003cc0f00f000c3030ccc30f0
noncomputable def c427tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430103f30fc3007301
noncomputable def c427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c427tll c427tlr
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcf0e00fccc2030b0c23038c020cf733d00f43c1cf04fc1c0f4f02
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c427t⟩
theorem c427tll_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tll.values = true := by
  decide +kernel
theorem c427tlr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tlr.values = true := by
  decide +kernel
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c427tll c427tlr (by decide +kernel) c427tll_closed c427tlr_closed
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 174064677
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf301c0c07c301f000700fcf03f00301c00f3c0f0000f000f0000c30030c03c000fc
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0030c0fb303ec030830020030bc0c2000f7c3c13cf0403c1c0307c0c1c0f07003d
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 2) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 302064677
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c10030700c1f0c040301c0c04f301c03f0003c003f300f0000c000f0f03c3c0fc
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf000cf0030000c303ecc0fb0003c0308300200308003df0f04f3c1c00f7c0c2
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 558064677
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc0300f4c020308301030403c00c00f003f03c1
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 942064677
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3300f4c020308301030403c00c00f003f03c1
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 1070064677
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3330fbc3e30083c100f40c20c04cfcf3f003c00c00f003f00c1
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 231672677
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c0c3c30c03ec0f4c02c0f8cc103070c1c0f0030c0c003c300403d
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 238072677
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d03070c1330703c00c303000f0c01
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30f03ec008c0200f8c03
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 14337272677
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff030cc02f0083c330f40c100f403c00c0c3030f00fd
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 385272677
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc2030c33d3008f020cf00c100c033000f003d
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 452472677
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc304f01030430103f30fccc0433c00f303c03c0030c0c3330c3c333c
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3030f0c33038f023308f0eccf703d0cf4fc10f073c100f4c02
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 455672677
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c1cc070010c04f0103f003c0cf00f000c0330c3c30fc
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc33c38cc230380c3300833dccf403dcf04fc1c0f4f02
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 458872677
noncomputable def c439tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c00f303c0cf00f000c3030ccc30f0
noncomputable def c439tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c307301c3f0c010c04f01
noncomputable def c439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c439tll c439tlr
noncomputable def c439trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300b33dc00b03dcf04fc100f433d
noncomputable def c439trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30cc0e3c0b0c23308f0e
noncomputable def c439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c439trl c439trr
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c439t⟩
theorem c439tll_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tll.values = true := by
  decide +kernel
theorem c439tlr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tlr.values = true := by
  decide +kernel
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c439tll c439tlr (by decide +kernel) c439tll_closed c439tlr_closed
theorem c439trl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439trl.values = true := by
  decide +kernel
theorem c439trr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439trr.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c439trl c439trr (by decide +kernel) c439trl_closed c439trr_closed
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 462072677
noncomputable def c440tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf003cc0f00f000c3030ccc30f0
noncomputable def c440tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430103f30fc3007301
noncomputable def c440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c440tll c440tlr
noncomputable def c440trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300833dccf403d0f073c13f0703d
noncomputable def c440trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30f0033308c0e3c3b303
noncomputable def c440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c440trl c440trr
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c440t⟩
theorem c440tll_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tll.values = true := by
  decide +kernel
theorem c440tlr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tlr.values = true := by
  decide +kernel
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c440tll c440tlr (by decide +kernel) c440tll_closed c440tlr_closed
theorem c440trl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440trl.values = true := by
  decide +kernel
theorem c440trr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440trr.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c440trl c440trr (by decide +kernel) c440trl_closed c440trr_closed
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 513272677
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2030c3020cf4c023c08001030403c00c03300cf003d
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 8385272677
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3cf00c100f4c3c00c033000f033c
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf330bcc203ccf023cf4c02f00bf02
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 10945272677
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4001030403d30f033c00c033000f0f3c
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccc2f3080f30c08f023cf4c02f00bf02
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 18625272677
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd3008c3df0f4cfd30f00c100c3c3000f003d
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc0f330fccff
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 8449272677
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf3c08f3d3008cc230f40c100f403c00c03300cf033d
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 11009272677
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc203cc3023cf4c023c08c3d030403d0cf00300cc003c000433d
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 836472677
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c1330703c00c303000f00c1
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cfc0ec0f4c0230380f3
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 839672677
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303ccc0ef03b0f3c0f70c100f700100c003c0304c02
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 842872677
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1c0f0c0100c303000f3c01
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333ccc0ec0f7002300bc0e
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 846072677
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303cfc0ec0cf0f3300803dc0f40c100c003cc304c0e
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 871672677
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f3c01
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cfc3ec0f4c0230f80f3
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 4737272677
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1c0f0c0100c303000f3c01
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cfcf3303c0f3c0f7002300b0f3
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 1028472677
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c1c304cc1cff30fc0ff00c1c0f0ff000f03f000c3030cfc00fc
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3c3ccfce03cccf3303b3fd300b03d3f0403d0ff4cce
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 1031672677
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073fcc0070c1c3f003c03f33f000c03f03fc03fc
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff333cc0f3c3cc3f33338c0230383fdc0f70fdcff4fce
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 1034872677
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff303c03f30fccfc0ff000c30300fc003c
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf43c1cf04fc103070c100070013004cc1
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c455tll c455tlr
noncomputable def c455trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33b00e30380cec008c020ff73fd000800e
noncomputable def c455trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff333cc3f3cfcc0f30f3b3ce3f3b0f3
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455trl.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455trr.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 1092472677
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf04fc133040c1c3043c10ff00fcc3f003c00c3030c0f33fc
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcccf303cf0f30fccc0e333b3fdc0f43fd3008fce
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 1095672677
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc100f43c103070c1cf043fccff00fc00c003cc3f3001
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcccf303cf0f30fccc0e333b3fdc3f43fd3008fce
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 1098872677
noncomputable def c458tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x1c3f03fccff303c00c303000f00fc
noncomputable def c458tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dcf04fc100f4cc130040c1c3043c1
noncomputable def c458tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c458tll c458tlr
noncomputable def c458trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cec038c0e0338c02cff4002c00800e
noncomputable def c458trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff333cc3f3cfcc0f30f3b3ce3f3b0f3
noncomputable def c458tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c458trl c458trr
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c458t⟩
theorem c458tll_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tll.values = true := by
  decide +kernel
theorem c458tlr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tlr.values = true := by
  decide +kernel
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c458tll c458tlr (by decide +kernel) c458tll_closed c458tlr_closed
theorem c458trl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458trl.values = true := by
  decide +kernel
theorem c458trr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458trr.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c458trl c458trr (by decide +kernel) c458trl_closed c458trr_closed
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 1156472677
noncomputable def c459tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf33f000f303c03c30f000c3030ccc03f0
noncomputable def c459tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304f0103070c1cff030103f30fc0ff3301
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c459tll c459tlr
noncomputable def c459trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08c023c08cc2c0f433dcf04fc100f733d
noncomputable def c459trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccfce03cf0f333383ce3f08c0e3c3b3ce
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c459t⟩
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tll.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tlr.values = true := by
  decide +kernel
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trl.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trr.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 1159672677
noncomputable def c460tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc0ff003c0cf00fcc3c03f000c033003c33f0
noncomputable def c460tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f43c1cf04fc13c040c1c004301cc070c1
noncomputable def c460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c460tll c460tlr
noncomputable def c460trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f08f0233083c20ff73fdccf40fdc3f4c02
noncomputable def c460trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcf0f333cc3f3cf38fce3c38cce0f380f3
noncomputable def c460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c460trl c460trr
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c460t⟩
theorem c460tll_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tll.values = true := by
  decide +kernel
theorem c460tlr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tlr.values = true := by
  decide +kernel
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c460tll c460tlr (by decide +kernel) c460tll_closed c460tlr_closed
theorem c460trl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460trl.values = true := by
  decide +kernel
theorem c460trr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460trr.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c460trl c460trr (by decide +kernel) c460trl_closed c460trr_closed
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 1162872677
noncomputable def c461tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f30fc0cf003cc0f333c0fc00f0c3c033000c3030ccc33f0
noncomputable def c461tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0403d0f070c133073c13c04301cc07001cff000130040c1
noncomputable def c461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c461tll c461tlr
noncomputable def c461trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf08fc233080c2c3083c2cc08c020c080020cf733dc008f02
noncomputable def c461trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cccf33f383cecf380f3c338f0e033830ec038c0ecc38cce
noncomputable def c461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c461trl c461trr
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c461t⟩
theorem c461tll_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tll.values = true := by
  decide +kernel
theorem c461tlr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tlr.values = true := by
  decide +kernel
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c461tll c461tlr (by decide +kernel) c461tll_closed c461tlr_closed
theorem c461trl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461trl.values = true := by
  decide +kernel
theorem c461trr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461trr.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c461trl c461trr (by decide +kernel) c461trl_closed c461trr_closed
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 718128677
noncomputable def c462tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303ccccc0003c0c0f00330000c03030cc0c03330
noncomputable def c462tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33334c0cd033340cc10ccf3333c0030400cd
noncomputable def c462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c462tll c462tlr
noncomputable def c462trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc038000e0c0383cc23c00830c23c308fcc2
noncomputable def c462trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccc0f3033ccc0330cc3b330e000cc00f3
noncomputable def c462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c462trl c462trr
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c462t⟩
theorem c462tll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tll.values = true := by
  decide +kernel
theorem c462tlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlr.values = true := by
  decide +kernel
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c462tll c462tlr (by decide +kernel) c462tll_closed c462tlr_closed
theorem c462trl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trl.values = true := by
  decide +kernel
theorem c462trr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trr.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c462trl c462trr (by decide +kernel) c462trl_closed c462trr_closed
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 718136677
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0103070fc0c07301c3c003c00c0c3003c00fc
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cc00ec038c0e03370cd0f073c13f04c02
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 718216677
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f040fc00c0c3000f30fc
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0e00cc00e03f70fd300b00e
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 718232677
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4cfc00c0c3000f3cfc
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc033003b00ef03b033
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 1038088677
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cc00e0f34c0230380fc0304cf000c00f000f03c1
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 1038096677
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0e00ccc0203343cd00383c100040c100f003003c0cf003f000d
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 1038144677
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0080fcd0000803c1033f000c100f340c3c0ffc0003c033c00030003c030f00f3c000fc
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fcccf3330fcccc33300cc0c3303ccc3f0e030383c0e000383c0203c083f020c0380033
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 2) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 1038152677
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0400fc033f000c1033c03ff0000c000f00c3c0003c
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fccc03303cccc3f30c0383f0e03f343002000380033
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 2) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 1038168677
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc103f0cfcf3f3cf000c00f033c003c
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033303bc0e00ccc020ff4ffdfff400e
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 1038176677
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf04cc1f3040c1c3f3c01c30703cf3c003cc3c0030c0c00f033c00fc
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333038033003bffd300b00ecff7cfd0ff7c3d3f07fc133f4ffd
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 1038224677
noncomputable def c472tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f03ff0000f00cf0000c000f00c3c03cf0
noncomputable def c472tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300800020c00803fd033f000c100f040ffd
noncomputable def c472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c472tll c472tlr
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fcccf3330fcccc33300cc0c3303ccc3f0e030383c0e000380f020fc080fc20c0380033
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c472t⟩
theorem c472tll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tll.values = true := by
  decide +kernel
theorem c472tlr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlr.values = true := by
  decide +kernel
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c472tll c472tlr (by decide +kernel) c472tll_closed c472tlr_closed
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 734128677
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380333308c023c0800e030403c0cf033000c0c303cc00cd
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 734176677
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf304c3d03070c1330403cc0f0c3000c3030f0c3c01
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cf00e00cf033f3f4c0203f70fd33f400e
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 798080677
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307c01030703c00c303000f0c01
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cf00ef304c020038033
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 16414080677
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c1003f0300100304003c000c0c030003c0c03c
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00330c0ccc00e0c00b300200038300e
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 2) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 164552677
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0200f80c100c0c3000f00cd
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 420552677
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30403c0cf0cf000c0c303cc0ff0
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c03e0cf8cc20f34c023c08fc2
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 484552677
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x13fc003c0cf0f3000c0c300cc0cf0
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f0803e0cf8f0203343cd3008cc2
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093
