import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c4356M : Machine 4 := unpackMachine4 12387997217
noncomputable def c4356tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0ccc033f00cff3c20cf08f3c20c0f8f0c2cc00bf0020c3f400303c0c000f1cc3f7f0c2
noncomputable def c4356tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3cf00f3cc3cf3033fff33f003fc0cfcfccc0f330fcccf3330cccf3333fccccff33
noncomputable def c4356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c4356tl c4356tr
noncomputable def c4356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c4356t⟩
theorem c4356tl_closed : every (GhostNGram.checkLocal c4356M c4356S 2) c4356tl.values = true := by
  decide +kernel
theorem c4356tr_closed : every (GhostNGram.checkLocal c4356M c4356S 2) c4356tr.values = true := by
  decide +kernel
theorem c4356t_closed : every (GhostNGram.checkLocal c4356M c4356S 2) c4356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c4356tl c4356tr (by decide +kernel) c4356tl_closed c4356tr_closed
noncomputable def c4356 : VerifiedNonhalting4 := ⟨c4356M,
  GhostNGram.check_neverHalts c4356M c4356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4356t_closed)⟩
noncomputable def c4357M : Machine 4 := unpackMachine4 12388477217
noncomputable def c4357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c33303ccc3e3308fc23cf8cfd03c433df3c0030f0c3f30ffc0ffd
noncomputable def c4357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4357t⟩
theorem c4357t_closed : every (GhostNGram.checkLocal c4357M c4357S 1) c4357t.values = true := by
  decide +kernel
noncomputable def c4357 : VerifiedNonhalting4 := ⟨c4357M,
  GhostNGram.check_neverHalts c4357M c4357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4357t_closed)⟩
noncomputable def c4358M : Machine 4 := unpackMachine4 12388797217
noncomputable def c4358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0203c4cfd3ff7cf000c3c30fcc3ff0
noncomputable def c4358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ccc00f0c3cf3e3308fc230f8033
noncomputable def c4358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c4358tl c4358tr
noncomputable def c4358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4358t⟩
theorem c4358tl_closed : every (GhostNGram.checkLocal c4358M c4358S 1) c4358tl.values = true := by
  decide +kernel
theorem c4358tr_closed : every (GhostNGram.checkLocal c4358M c4358S 1) c4358tr.values = true := by
  decide +kernel
theorem c4358t_closed : every (GhostNGram.checkLocal c4358M c4358S 1) c4358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c4358tl c4358tr (by decide +kernel) c4358tl_closed c4358tr_closed
noncomputable def c4358 : VerifiedNonhalting4 := ⟨c4358M,
  GhostNGram.check_neverHalts c4358M c4358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4358t_closed)⟩
noncomputable def c4359M : Machine 4 := unpackMachine4 12389597217
noncomputable def c4359tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x139d8003cc24e76064b368002800058ede7600032c80048075cba000a000eab527480003820000000060005580001800000000ca077948000382
noncomputable def c4359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a56483cef2000183f3bc800048300003ab920c0004256483de772b4b368e9380004830012384b368004cad2cda4e772b4b36b2938000483
noncomputable def c4359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3821851454682) c4359tll c4359tlr
noncomputable def c4359trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x139d800c967de76003259c09cda56dcbcef3695b72c09c8003857027201c372c09cb256dcb0000384ac9c0004ad2b27cef2003372f3bcb256dcb
noncomputable def c4359trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcef32b4adbc09c8192b6fcef2064adbc09ccad2b6f0013695a59d39dda569670012c95a59d39db256967de76c95a59f79dda56967
noncomputable def c4359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208420711) c4359trl c4359trr
noncomputable def c4359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 481047) c4359tl c4359tr
noncomputable def c4359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d2b325600eb2b48709019200e000300018000), (unpackWindows 11 3 5 0x1bced39de7790273bca52748009ca4e749c0028000), c4359t⟩
theorem c4359tll_closed : every (GhostNGram.checkLocal c4359M c4359S 2) c4359tll.values = true := by
  decide +kernel
theorem c4359tlr_closed : every (GhostNGram.checkLocal c4359M c4359S 2) c4359tlr.values = true := by
  decide +kernel
theorem c4359tl_closed : every (GhostNGram.checkLocal c4359M c4359S 2) c4359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3821851454682) c4359tll c4359tlr (by decide +kernel) c4359tll_closed c4359tlr_closed
theorem c4359trl_closed : every (GhostNGram.checkLocal c4359M c4359S 2) c4359trl.values = true := by
  decide +kernel
theorem c4359trr_closed : every (GhostNGram.checkLocal c4359M c4359S 2) c4359trr.values = true := by
  decide +kernel
theorem c4359tr_closed : every (GhostNGram.checkLocal c4359M c4359S 2) c4359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208420711) c4359trl c4359trr (by decide +kernel) c4359trl_closed c4359trr_closed
theorem c4359t_closed : every (GhostNGram.checkLocal c4359M c4359S 2) c4359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 481047) c4359tl c4359tr (by decide +kernel) c4359tl_closed c4359tr_closed
noncomputable def c4359 : VerifiedNonhalting4 := ⟨c4359M,
  GhostNGram.check_neverHalts c4359M c4359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4359t_closed)⟩
noncomputable def c4360M : Machine 4 := unpackMachine4 12390397217
noncomputable def c4360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fc8c3e0ccccfd00c3c3003c4cf2
noncomputable def c4360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4360t⟩
theorem c4360t_closed : every (GhostNGram.checkLocal c4360M c4360S 1) c4360t.values = true := by
  decide +kernel
noncomputable def c4360 : VerifiedNonhalting4 := ⟨c4360M,
  GhostNGram.check_neverHalts c4360M c4360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4360t_closed)⟩
noncomputable def c4361M : Machine 4 := unpackMachine4 12579357357
noncomputable def c4361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc03c7c0cfc33ccc03c3cf000c3c30fcc3ff0
noncomputable def c4361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccfe3ff83333ff4c3e30f4f3d33f4f3e
noncomputable def c4361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4361tl c4361tr
noncomputable def c4361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4361t⟩
theorem c4361tl_closed : every (GhostNGram.checkLocal c4361M c4361S 1) c4361tl.values = true := by
  decide +kernel
theorem c4361tr_closed : every (GhostNGram.checkLocal c4361M c4361S 1) c4361tr.values = true := by
  decide +kernel
theorem c4361t_closed : every (GhostNGram.checkLocal c4361M c4361S 1) c4361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4361tl c4361tr (by decide +kernel) c4361tl_closed c4361tr_closed
noncomputable def c4361 : VerifiedNonhalting4 := ⟨c4361M,
  GhostNGram.check_neverHalts c4361M c4361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4361t_closed)⟩
noncomputable def c4362M : Machine 4 := unpackMachine4 12579357377
noncomputable def c4362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33ccc03c3cf000c3c30fcc3ff0
noncomputable def c4362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f8ffe0cccc3e0fc4cfd3ff4f3e
noncomputable def c4362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4362tl c4362tr
noncomputable def c4362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4362t⟩
theorem c4362tl_closed : every (GhostNGram.checkLocal c4362M c4362S 1) c4362tl.values = true := by
  decide +kernel
theorem c4362tr_closed : every (GhostNGram.checkLocal c4362M c4362S 1) c4362tr.values = true := by
  decide +kernel
theorem c4362t_closed : every (GhostNGram.checkLocal c4362M c4362S 1) c4362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4362tl c4362tr (by decide +kernel) c4362tl_closed c4362tr_closed
noncomputable def c4362 : VerifiedNonhalting4 := ⟨c4362M,
  GhostNGram.check_neverHalts c4362M c4362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4362t_closed)⟩
noncomputable def c4363M : Machine 4 := unpackMachine4 12579357577
noncomputable def c4363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c3cfcf3cfc03c3cf000c3c30fcc3ff0
noncomputable def c4363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f8ffe0cccc3e0fc4cfd3ff4f3e
noncomputable def c4363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4363tl c4363tr
noncomputable def c4363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4363t⟩
theorem c4363tl_closed : every (GhostNGram.checkLocal c4363M c4363S 1) c4363tl.values = true := by
  decide +kernel
theorem c4363tr_closed : every (GhostNGram.checkLocal c4363M c4363S 1) c4363tr.values = true := by
  decide +kernel
theorem c4363t_closed : every (GhostNGram.checkLocal c4363M c4363S 1) c4363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4363tl c4363tr (by decide +kernel) c4363tl_closed c4363tr_closed
noncomputable def c4363 : VerifiedNonhalting4 := ⟨c4363M,
  GhostNGram.check_neverHalts c4363M c4363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4363t_closed)⟩
noncomputable def c4364M : Machine 4 := unpackMachine4 12643357217
noncomputable def c4364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc3cf3ff4c3e3cfbff003c7f3000c3c30f3c0cfd
noncomputable def c4364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4364t⟩
theorem c4364t_closed : every (GhostNGram.checkLocal c4364M c4364S 1) c4364t.values = true := by
  decide +kernel
noncomputable def c4364 : VerifiedNonhalting4 := ⟨c4364M,
  GhostNGram.check_neverHalts c4364M c4364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4364t_closed)⟩
noncomputable def c4365M : Machine 4 := unpackMachine4 12707677217
noncomputable def c4365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f403d0cf40fdf3c3ff000c3c30fcc00f1
noncomputable def c4365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ccc0f30fccc3e3ff40c20f08f3e
noncomputable def c4365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4365tl c4365tr
noncomputable def c4365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4365t⟩
theorem c4365tl_closed : every (GhostNGram.checkLocal c4365M c4365S 1) c4365tl.values = true := by
  decide +kernel
theorem c4365tr_closed : every (GhostNGram.checkLocal c4365M c4365S 1) c4365tr.values = true := by
  decide +kernel
theorem c4365t_closed : every (GhostNGram.checkLocal c4365M c4365S 1) c4365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4365tl c4365tr (by decide +kernel) c4365tl_closed c4365tr_closed
noncomputable def c4365 : VerifiedNonhalting4 := ⟨c4365M,
  GhostNGram.check_neverHalts c4365M c4365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4365t_closed)⟩
noncomputable def c4366M : Machine 4 := unpackMachine4 12707997217
noncomputable def c4366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f0c3c03330f8f3e0cccffd03c4cfdf3c0030f0c3f30ffc00c2
noncomputable def c4366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4366t⟩
theorem c4366t_closed : every (GhostNGram.checkLocal c4366M c4366S 1) c4366t.values = true := by
  decide +kernel
noncomputable def c4366 : VerifiedNonhalting4 := ⟨c4366M,
  GhostNGram.check_neverHalts c4366M c4366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4366t_closed)⟩
noncomputable def c4367M : Machine 4 := unpackMachine4 12708317217
noncomputable def c4367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc3cf30f8ffd0308f3e03c7cf0ffc033000c3c30fcc0cfd
noncomputable def c4367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4367t⟩
theorem c4367t_closed : every (GhostNGram.checkLocal c4367M c4367S 1) c4367t.values = true := by
  decide +kernel
noncomputable def c4367 : VerifiedNonhalting4 := ⟨c4367M,
  GhostNGram.check_neverHalts c4367M c4367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4367t_closed)⟩
noncomputable def c4368M : Machine 4 := unpackMachine4 12708477217
noncomputable def c4368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0cc40f10cf7cf000c3c30fcc3ff0
noncomputable def c4368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3cf833303ccfc20308cc20f08c3e
noncomputable def c4368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4368tl c4368tr
noncomputable def c4368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4368t⟩
theorem c4368tl_closed : every (GhostNGram.checkLocal c4368M c4368S 1) c4368tl.values = true := by
  decide +kernel
theorem c4368tr_closed : every (GhostNGram.checkLocal c4368M c4368S 1) c4368tr.values = true := by
  decide +kernel
theorem c4368t_closed : every (GhostNGram.checkLocal c4368M c4368S 1) c4368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4368tl c4368tr (by decide +kernel) c4368tl_closed c4368tr_closed
noncomputable def c4368 : VerifiedNonhalting4 := ⟨c4368M,
  GhostNGram.check_neverHalts c4368M c4368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4368t_closed)⟩
noncomputable def c4369M : Machine 4 := unpackMachine4 12708637217
noncomputable def c4369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3cf833303080020c08c3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4369t⟩
theorem c4369t_closed : every (GhostNGram.checkLocal c4369M c4369S 1) c4369t.values = true := by
  decide +kernel
noncomputable def c4369 : VerifiedNonhalting4 := ⟨c4369M,
  GhostNGram.check_neverHalts c4369M c4369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4369t_closed)⟩
noncomputable def c4370M : Machine 4 := unpackMachine4 12708797217
noncomputable def c4370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330f3cc3e3ff40c23cfbff003c7f3000c3c30f3c0cfd
noncomputable def c4370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4370t⟩
theorem c4370t_closed : every (GhostNGram.checkLocal c4370M c4370S 1) c4370t.values = true := by
  decide +kernel
noncomputable def c4370 : VerifiedNonhalting4 := ⟨c4370M,
  GhostNGram.check_neverHalts c4370M c4370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4370t_closed)⟩
noncomputable def c4371M : Machine 4 := unpackMachine4 12709277217
noncomputable def c4371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c333033cc3e3ff40f23cf8f3d03c4c3df3c0030f0c3f30ffc0cfd
noncomputable def c4371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4371t⟩
theorem c4371t_closed : every (GhostNGram.checkLocal c4371M c4371S 1) c4371t.values = true := by
  decide +kernel
noncomputable def c4371 : VerifiedNonhalting4 := ⟨c4371M,
  GhostNGram.check_neverHalts c4371M c4371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4371t_closed)⟩
noncomputable def c4372M : Machine 4 := unpackMachine4 12709437217
noncomputable def c4372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330f3cc3e3ff40f23cfbff003c7f3000c3c30f3c0cfd
noncomputable def c4372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4372t⟩
theorem c4372t_closed : every (GhostNGram.checkLocal c4372M c4372S 1) c4372t.values = true := by
  decide +kernel
noncomputable def c4372 : VerifiedNonhalting4 := ⟨c4372M,
  GhostNGram.check_neverHalts c4372M c4372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4372t_closed)⟩
noncomputable def c4373M : Machine 4 := unpackMachine4 12709597217
noncomputable def c4373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40f133f7cf000c3c30fcc3ff0
noncomputable def c4373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f3c3c33330f8f3e00cc00f
noncomputable def c4373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4373tl c4373tr
noncomputable def c4373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4373t⟩
theorem c4373tl_closed : every (GhostNGram.checkLocal c4373M c4373S 1) c4373tl.values = true := by
  decide +kernel
theorem c4373tr_closed : every (GhostNGram.checkLocal c4373M c4373S 1) c4373tr.values = true := by
  decide +kernel
theorem c4373t_closed : every (GhostNGram.checkLocal c4373M c4373S 1) c4373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4373tl c4373tr (by decide +kernel) c4373tl_closed c4373tr_closed
noncomputable def c4373 : VerifiedNonhalting4 := ⟨c4373M,
  GhostNGram.check_neverHalts c4373M c4373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4373t_closed)⟩
noncomputable def c4374M : Machine 4 := unpackMachine4 12710237217
noncomputable def c4374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc3cf30f80f20fc8f3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4374t⟩
theorem c4374t_closed : every (GhostNGram.checkLocal c4374M c4374S 1) c4374t.values = true := by
  decide +kernel
noncomputable def c4374 : VerifiedNonhalting4 := ⟨c4374M,
  GhostNGram.check_neverHalts c4374M c4374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4374t_closed)⟩
noncomputable def c4375M : Machine 4 := unpackMachine4 12710397217
noncomputable def c4375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ccc3f330f80f20fc8f3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4375t⟩
theorem c4375t_closed : every (GhostNGram.checkLocal c4375M c4375S 1) c4375t.values = true := by
  decide +kernel
noncomputable def c4375 : VerifiedNonhalting4 := ⟨c4375M,
  GhostNGram.check_neverHalts c4375M c4375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4375t_closed)⟩
noncomputable def c4376M : Machine 4 := unpackMachine4 14115357237
noncomputable def c4376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffccfd30f83ff33300f100c3c30c0330f1
noncomputable def c4376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4376t⟩
theorem c4376t_closed : every (GhostNGram.checkLocal c4376M c4376S 1) c4376t.values = true := by
  decide +kernel
noncomputable def c4376 : VerifiedNonhalting4 := ⟨c4376M,
  GhostNGram.check_neverHalts c4376M c4376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4376t_closed)⟩
noncomputable def c4377M : Machine 4 := unpackMachine4 14243357257
noncomputable def c4377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f4c3e330c0f100c3c30333303d
noncomputable def c4377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4377t⟩
theorem c4377t_closed : every (GhostNGram.checkLocal c4377M c4377S 1) c4377t.values = true := by
  decide +kernel
noncomputable def c4377 : VerifiedNonhalting4 := ⟨c4377M,
  GhostNGram.check_neverHalts c4377M c4377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4377t_closed)⟩
noncomputable def c4378M : Machine 4 := unpackMachine4 14499357257
noncomputable def c4378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfd30f8cc333300f100c3c300c3303d
noncomputable def c4378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4378t⟩
theorem c4378t_closed : every (GhostNGram.checkLocal c4378M c4378S 1) c4378t.values = true := by
  decide +kernel
noncomputable def c4378 : VerifiedNonhalting4 := ⟨c4378M,
  GhostNGram.check_neverHalts c4378M c4378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4378t_closed)⟩
noncomputable def c4379M : Machine 4 := unpackMachine4 14691357257
noncomputable def c4379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333dc3f40f13330fccc0f7cf03fc3f3000c3c3033c3ff0
noncomputable def c4379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc3ff330c3c33f0cf3e000cffd0ff73fd30f8303
noncomputable def c4379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4379tl c4379tr
noncomputable def c4379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4379t⟩
theorem c4379tl_closed : every (GhostNGram.checkLocal c4379M c4379S 1) c4379tl.values = true := by
  decide +kernel
theorem c4379tr_closed : every (GhostNGram.checkLocal c4379M c4379S 1) c4379tr.values = true := by
  decide +kernel
theorem c4379t_closed : every (GhostNGram.checkLocal c4379M c4379S 1) c4379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4379tl c4379tr (by decide +kernel) c4379tl_closed c4379tr_closed
noncomputable def c4379 : VerifiedNonhalting4 := ⟨c4379M,
  GhostNGram.check_neverHalts c4379M c4379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4379t_closed)⟩
noncomputable def c4380M : Machine 4 := unpackMachine4 14947357257
noncomputable def c4380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ccc3ef0fbcf333f40f1c0f4ccc00c3c30f333cfd
noncomputable def c4380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4380t⟩
theorem c4380t_closed : every (GhostNGram.checkLocal c4380M c4380S 1) c4380t.values = true := by
  decide +kernel
noncomputable def c4380 : VerifiedNonhalting4 := ⟨c4380M,
  GhostNGram.check_neverHalts c4380M c4380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4380t_closed)⟩
noncomputable def c4381M : Machine 4 := unpackMachine4 15011357257
noncomputable def c4381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3ccc3e33cfc3f33f40f1c0f4ccc00c3c30f333cfd
noncomputable def c4381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4381t⟩
theorem c4381t_closed : every (GhostNGram.checkLocal c4381M c4381S 1) c4381t.values = true := by
  decide +kernel
noncomputable def c4381 : VerifiedNonhalting4 := ⟨c4381M,
  GhostNGram.check_neverHalts c4381M c4381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4381t_closed)⟩
noncomputable def c4382M : Machine 4 := unpackMachine4 15139357257
noncomputable def c4382tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc00f3033cc3cf3030cc000c0f03003fc0f0cc
noncomputable def c4382tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f400fd303f4c03d3ff3000f103fc7c03d
noncomputable def c4382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c4382tll c4382tlr
noncomputable def c4382trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffef3ff4303e0cff80ffd00ff4c3fdf0ff4cffd
noncomputable def c4382trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc3ff33ffccf3f33c3cc03f30cfcc0ff3
noncomputable def c4382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c4382trl c4382trr
noncomputable def c4382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c4382tl c4382tr
noncomputable def c4382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4382t⟩
theorem c4382tll_closed : every (GhostNGram.checkLocal c4382M c4382S 2) c4382tll.values = true := by
  decide +kernel
theorem c4382tlr_closed : every (GhostNGram.checkLocal c4382M c4382S 2) c4382tlr.values = true := by
  decide +kernel
theorem c4382tl_closed : every (GhostNGram.checkLocal c4382M c4382S 2) c4382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c4382tll c4382tlr (by decide +kernel) c4382tll_closed c4382tlr_closed
theorem c4382trl_closed : every (GhostNGram.checkLocal c4382M c4382S 2) c4382trl.values = true := by
  decide +kernel
theorem c4382trr_closed : every (GhostNGram.checkLocal c4382M c4382S 2) c4382trr.values = true := by
  decide +kernel
theorem c4382tr_closed : every (GhostNGram.checkLocal c4382M c4382S 2) c4382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c4382trl c4382trr (by decide +kernel) c4382trl_closed c4382trr_closed
theorem c4382t_closed : every (GhostNGram.checkLocal c4382M c4382S 2) c4382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c4382tl c4382tr (by decide +kernel) c4382tl_closed c4382tr_closed
noncomputable def c4382 : VerifiedNonhalting4 := ⟨c4382M,
  GhostNGram.check_neverHalts c4382M c4382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4382t_closed)⟩
noncomputable def c4383M : Machine 4 := unpackMachine4 15203357257
noncomputable def c4383tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff30f3cc0ff30f0cc000c0f0300c33033cc
noncomputable def c4383tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff430fd00ff4c0fd03fc4c03df00f7c0fd
noncomputable def c4383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c4383tll c4383tlr
noncomputable def c4383trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff8303e0cffbcffd0cff40ffd33ff43ffd
noncomputable def c4383trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffcfff300ffc0ff33c3cc33f33cfcc3ff3
noncomputable def c4383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c4383trl c4383trr
noncomputable def c4383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c4383tl c4383tr
noncomputable def c4383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4383t⟩
theorem c4383tll_closed : every (GhostNGram.checkLocal c4383M c4383S 2) c4383tll.values = true := by
  decide +kernel
theorem c4383tlr_closed : every (GhostNGram.checkLocal c4383M c4383S 2) c4383tlr.values = true := by
  decide +kernel
theorem c4383tl_closed : every (GhostNGram.checkLocal c4383M c4383S 2) c4383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c4383tll c4383tlr (by decide +kernel) c4383tll_closed c4383tlr_closed
theorem c4383trl_closed : every (GhostNGram.checkLocal c4383M c4383S 2) c4383trl.values = true := by
  decide +kernel
theorem c4383trr_closed : every (GhostNGram.checkLocal c4383M c4383S 2) c4383trr.values = true := by
  decide +kernel
theorem c4383tr_closed : every (GhostNGram.checkLocal c4383M c4383S 2) c4383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c4383trl c4383trr (by decide +kernel) c4383trl_closed c4383trr_closed
theorem c4383t_closed : every (GhostNGram.checkLocal c4383M c4383S 2) c4383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c4383tl c4383tr (by decide +kernel) c4383tl_closed c4383tr_closed
noncomputable def c4383 : VerifiedNonhalting4 := ⟨c4383M,
  GhostNGram.check_neverHalts c4383M c4383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4383t_closed)⟩
noncomputable def c4384M : Machine 4 := unpackMachine4 15267357257
noncomputable def c4384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e0ff8cf303c703d00c3c303330cfd
noncomputable def c4384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4384t⟩
theorem c4384t_closed : every (GhostNGram.checkLocal c4384M c4384S 1) c4384t.values = true := by
  decide +kernel
noncomputable def c4384 : VerifiedNonhalting4 := ⟨c4384M,
  GhostNGram.check_neverHalts c4384M c4384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4384t_closed)⟩
noncomputable def c4385M : Machine 4 := unpackMachine4 15331357257
noncomputable def c4385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f4c3e33cc0f100c3c30333303d
noncomputable def c4385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4385t⟩
theorem c4385t_closed : every (GhostNGram.checkLocal c4385M c4385S 1) c4385t.values = true := by
  decide +kernel
noncomputable def c4385 : VerifiedNonhalting4 := ⟨c4385M,
  GhostNGram.check_neverHalts c4385M c4385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4385t_closed)⟩
noncomputable def c4386M : Machine 4 := unpackMachine4 14179357277
noncomputable def c4386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd33300f1c3c40cc00c0c30f0c30cc
noncomputable def c4386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffcf0cfc30ffcc3e33f403ec0f83c3
noncomputable def c4386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4386tl c4386tr
noncomputable def c4386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4386t⟩
theorem c4386tl_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386tl.values = true := by
  decide +kernel
theorem c4386tr_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386tr.values = true := by
  decide +kernel
theorem c4386t_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4386tl c4386tr (by decide +kernel) c4386tl_closed c4386tr_closed
noncomputable def c4386 : VerifiedNonhalting4 := ⟨c4386M,
  GhostNGram.check_neverHalts c4386M c4386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4386t_closed)⟩
noncomputable def c4387M : Machine 4 := unpackMachine4 14243357277
noncomputable def c4387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffcfc30ffc3c3c0f8c3ecf0f0fdc3c40fd333003030c3c3003c4cfd
noncomputable def c4387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4387t⟩
theorem c4387t_closed : every (GhostNGram.checkLocal c4387M c4387S 1) c4387t.values = true := by
  decide +kernel
noncomputable def c4387 : VerifiedNonhalting4 := ⟨c4387M,
  GhostNGram.check_neverHalts c4387M c4387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4387t_closed)⟩
noncomputable def c4388M : Machine 4 := unpackMachine4 14691357277
noncomputable def c4388tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f400f1303f430cc0ffc33ff00f33033f0cfcc0ff30cf0c00030cc0c0f0303f0c333f0
noncomputable def c4388tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc3fc303cfc33c30300c0f0303f0ccf3e330f83c3e300f83cfd03ff4cffd0c0f80003
noncomputable def c4388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c4388tl c4388tr
noncomputable def c4388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c4388t⟩
theorem c4388tl_closed : every (GhostNGram.checkLocal c4388M c4388S 2) c4388tl.values = true := by
  decide +kernel
theorem c4388tr_closed : every (GhostNGram.checkLocal c4388M c4388S 2) c4388tr.values = true := by
  decide +kernel
theorem c4388t_closed : every (GhostNGram.checkLocal c4388M c4388S 2) c4388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c4388tl c4388tr (by decide +kernel) c4388tl_closed c4388tr_closed
noncomputable def c4388 : VerifiedNonhalting4 := ⟨c4388M,
  GhostNGram.check_neverHalts c4388M c4388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4388t_closed)⟩
noncomputable def c4389M : Machine 4 := unpackMachine4 14819357277
noncomputable def c4389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f103f70fd3333ccc00c0c30f0c00f1
noncomputable def c4389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffcfccff3c0f8c3e0fcfff3
noncomputable def c4389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4389tl c4389tr
noncomputable def c4389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4389t⟩
theorem c4389tl_closed : every (GhostNGram.checkLocal c4389M c4389S 1) c4389tl.values = true := by
  decide +kernel
theorem c4389tr_closed : every (GhostNGram.checkLocal c4389M c4389S 1) c4389tr.values = true := by
  decide +kernel
theorem c4389t_closed : every (GhostNGram.checkLocal c4389M c4389S 1) c4389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4389tl c4389tr (by decide +kernel) c4389tl_closed c4389tr_closed
noncomputable def c4389 : VerifiedNonhalting4 := ⟨c4389M,
  GhostNGram.check_neverHalts c4389M c4389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4389t_closed)⟩
noncomputable def c4390M : Machine 4 := unpackMachine4 14883357277
noncomputable def c4390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f103f70fd3333ccc00c0c30f0c00f1
noncomputable def c4390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffcfccff3c0f8c3e0fcfff3
noncomputable def c4390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4390tl c4390tr
noncomputable def c4390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4390t⟩
theorem c4390tl_closed : every (GhostNGram.checkLocal c4390M c4390S 1) c4390tl.values = true := by
  decide +kernel
theorem c4390tr_closed : every (GhostNGram.checkLocal c4390M c4390S 1) c4390tr.values = true := by
  decide +kernel
theorem c4390t_closed : every (GhostNGram.checkLocal c4390M c4390S 1) c4390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4390tl c4390tr (by decide +kernel) c4390tl_closed c4390tr_closed
noncomputable def c4390 : VerifiedNonhalting4 := ⟨c4390M,
  GhostNGram.check_neverHalts c4390M c4390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4390t_closed)⟩
noncomputable def c4391M : Machine 4 := unpackMachine4 15139357277
noncomputable def c4391t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f300ffc303e0c3f4c03e00ff80fcc003c4f030000c330300c330c0fd
noncomputable def c4391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c4391t⟩
theorem c4391t_closed : every (GhostNGram.checkLocal c4391M c4391S 2) c4391t.values = true := by
  decide +kernel
noncomputable def c4391 : VerifiedNonhalting4 := ⟨c4391M,
  GhostNGram.check_neverHalts c4391M c4391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4391t_closed)⟩
noncomputable def c4392M : Machine 4 := unpackMachine4 15203357277
noncomputable def c4392tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ae9ae2b7449ba6b8add126e98e2b744001a38add11ae98e2b744001ab8add1000680037446ba6000dd11ae480001800000000060005480001809b9200006026e98003744
noncomputable def c4392tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x35c38ae334b370e2b8cd000038aead40002e2bab5000a38ae3340d700038a52cdc000e2940002ea72810166b8add500000003281000a000e295d3700038a5
noncomputable def c4392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24039831380) c4392tll c4392tlr
noncomputable def c4392trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x74dc01c66b80d745719ae000b15d66780d700719ae2cdc01c66b8002800048e035c0001238b372e2b8cd000ab8ae3340d72e2b8cd74dcb8ae335d37000048e
noncomputable def c4392trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6ba715c56ee6e9c5715bb9ba601c56ec006c5715bb016715c56ec00680715bb016601c56ec000007169774dd15c66b80004575383000115c5a5dae980715bb
noncomputable def c4392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770751011246) c4392trl c4392trr
noncomputable def c4392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2007643633869) c4392tl c4392tr
noncomputable def c4392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x115d62b880715c5638ac0018000), (unpackWindows 9 3 5 0x4dd36ba602cdd37166e035c00340028000), c4392t⟩
theorem c4392tll_closed : every (GhostNGram.checkLocal c4392M c4392S 2) c4392tll.values = true := by
  decide +kernel
theorem c4392tlr_closed : every (GhostNGram.checkLocal c4392M c4392S 2) c4392tlr.values = true := by
  decide +kernel
theorem c4392tl_closed : every (GhostNGram.checkLocal c4392M c4392S 2) c4392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24039831380) c4392tll c4392tlr (by decide +kernel) c4392tll_closed c4392tlr_closed
theorem c4392trl_closed : every (GhostNGram.checkLocal c4392M c4392S 2) c4392trl.values = true := by
  decide +kernel
theorem c4392trr_closed : every (GhostNGram.checkLocal c4392M c4392S 2) c4392trr.values = true := by
  decide +kernel
theorem c4392tr_closed : every (GhostNGram.checkLocal c4392M c4392S 2) c4392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770751011246) c4392trl c4392trr (by decide +kernel) c4392trl_closed c4392trr_closed
theorem c4392t_closed : every (GhostNGram.checkLocal c4392M c4392S 2) c4392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2007643633869) c4392tl c4392tr (by decide +kernel) c4392tl_closed c4392tr_closed
noncomputable def c4392 : VerifiedNonhalting4 := ⟨c4392M,
  GhostNGram.check_neverHalts c4392M c4392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4392t_closed)⟩
noncomputable def c4393M : Machine 4 := unpackMachine4 14243357297
noncomputable def c4393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03f0fff3c330f83c33f0f0fdc3c40fd333003030c3c3003c4cfd
noncomputable def c4393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4393t⟩
theorem c4393t_closed : every (GhostNGram.checkLocal c4393M c4393S 1) c4393t.values = true := by
  decide +kernel
noncomputable def c4393 : VerifiedNonhalting4 := ⟨c4393M,
  GhostNGram.check_neverHalts c4393M c4393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4393t_closed)⟩
noncomputable def c4394M : Machine 4 := unpackMachine4 14883357297
noncomputable def c4394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f103f70fd3333ccc00c0c30f0c00f1
noncomputable def c4394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff3fcfff330f83f3cfcf03f
noncomputable def c4394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4394tl c4394tr
noncomputable def c4394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4394t⟩
theorem c4394tl_closed : every (GhostNGram.checkLocal c4394M c4394S 1) c4394tl.values = true := by
  decide +kernel
theorem c4394tr_closed : every (GhostNGram.checkLocal c4394M c4394S 1) c4394tr.values = true := by
  decide +kernel
theorem c4394t_closed : every (GhostNGram.checkLocal c4394M c4394S 1) c4394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4394tl c4394tr (by decide +kernel) c4394tl_closed c4394tr_closed
noncomputable def c4394 : VerifiedNonhalting4 := ⟨c4394M,
  GhostNGram.check_neverHalts c4394M c4394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4394t_closed)⟩
noncomputable def c4395M : Machine 4 := unpackMachine4 14115357337
noncomputable def c4395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83ff3ff40f133f4c3e3333ff00c33f3000c3c30f3c0fcc
noncomputable def c4395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4395t⟩
theorem c4395t_closed : every (GhostNGram.checkLocal c4395M c4395S 1) c4395t.values = true := by
  decide +kernel
noncomputable def c4395 : VerifiedNonhalting4 := ⟨c4395M,
  GhostNGram.check_neverHalts c4395M c4395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4395t_closed)⟩
noncomputable def c4396M : Machine 4 := unpackMachine4 14499357357
noncomputable def c4396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3e030cffd0cf4cfd30f8fccffc0cccfcc0030f0c0330f3c00f1
noncomputable def c4396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4396t⟩
theorem c4396t_closed : every (GhostNGram.checkLocal c4396M c4396S 1) c4396t.values = true := by
  decide +kernel
noncomputable def c4396 : VerifiedNonhalting4 := ⟨c4396M,
  GhostNGram.check_neverHalts c4396M c4396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4396t_closed)⟩
noncomputable def c4397M : Machine 4 := unpackMachine4 15139357357
noncomputable def c4397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f33fcc3330f0cfc33ccc30303f0ffc3f3000c3c30f3c3c0c
noncomputable def c4397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3ff8f3e33f80f33ff4f3d33f4c3d0fc403d0cf4c3e
noncomputable def c4397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4397tl c4397tr
noncomputable def c4397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4397t⟩
theorem c4397tl_closed : every (GhostNGram.checkLocal c4397M c4397S 1) c4397tl.values = true := by
  decide +kernel
theorem c4397tr_closed : every (GhostNGram.checkLocal c4397M c4397S 1) c4397tr.values = true := by
  decide +kernel
theorem c4397t_closed : every (GhostNGram.checkLocal c4397M c4397S 1) c4397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4397tl c4397tr (by decide +kernel) c4397tl_closed c4397tr_closed
noncomputable def c4397 : VerifiedNonhalting4 := ⟨c4397M,
  GhostNGram.check_neverHalts c4397M c4397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4397t_closed)⟩
noncomputable def c4398M : Machine 4 := unpackMachine4 14499357377
noncomputable def c4398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c4398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0cf8f3e0f0cffd03c4cfd0ff4c3e
noncomputable def c4398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c4398tl c4398tr
noncomputable def c4398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4398t⟩
theorem c4398tl_closed : every (GhostNGram.checkLocal c4398M c4398S 1) c4398tl.values = true := by
  decide +kernel
theorem c4398tr_closed : every (GhostNGram.checkLocal c4398M c4398S 1) c4398tr.values = true := by
  decide +kernel
theorem c4398t_closed : every (GhostNGram.checkLocal c4398M c4398S 1) c4398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c4398tl c4398tr (by decide +kernel) c4398tl_closed c4398tr_closed
noncomputable def c4398 : VerifiedNonhalting4 := ⟨c4398M,
  GhostNGram.check_neverHalts c4398M c4398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4398t_closed)⟩
noncomputable def c4399M : Machine 4 := unpackMachine4 15139357377
noncomputable def c4399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f33fccf030cccf3303f03fc0cf000c3c30f3c3ff0
noncomputable def c4399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30ffcf3e33f8ffe3ff4c3e0fc4cfd0ff433e
noncomputable def c4399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4399tl c4399tr
noncomputable def c4399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4399t⟩
theorem c4399tl_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399tl.values = true := by
  decide +kernel
theorem c4399tr_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399tr.values = true := by
  decide +kernel
theorem c4399t_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4399tl c4399tr (by decide +kernel) c4399tl_closed c4399tr_closed
noncomputable def c4399 : VerifiedNonhalting4 := ⟨c4399M,
  GhostNGram.check_neverHalts c4399M c4399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4399t_closed)⟩
noncomputable def c4400M : Machine 4 := unpackMachine4 14115357437
noncomputable def c4400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3f4c3e0fffcfc03c7c3c00c3c3033f0cfd
noncomputable def c4400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4400t⟩
theorem c4400t_closed : every (GhostNGram.checkLocal c4400M c4400S 1) c4400t.values = true := by
  decide +kernel
noncomputable def c4400 : VerifiedNonhalting4 := ⟨c4400M,
  GhostNGram.check_neverHalts c4400M c4400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4400t_closed)⟩
noncomputable def c4401M : Machine 4 := unpackMachine4 14115517457
noncomputable def c4401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c3103c4cf1f0f0cfc00c3030f0c3cfc
noncomputable def c4401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff30fbc3e33f7cfdf008cff
noncomputable def c4401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4401tl c4401tr
noncomputable def c4401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4401t⟩
theorem c4401tl_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401tl.values = true := by
  decide +kernel
theorem c4401tr_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401tr.values = true := by
  decide +kernel
theorem c4401t_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4401tl c4401tr (by decide +kernel) c4401tl_closed c4401tr_closed
noncomputable def c4401 : VerifiedNonhalting4 := ⟨c4401M,
  GhostNGram.check_neverHalts c4401M c4401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4401t_closed)⟩
noncomputable def c4402M : Machine 4 := unpackMachine4 14115677457
noncomputable def c4402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3103c70f133f3cfc00c3c30f0f3031
noncomputable def c4402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff30f8cfff3f4c02f00bcff
noncomputable def c4402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4402tl c4402tr
noncomputable def c4402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4402t⟩
theorem c4402tl_closed : every (GhostNGram.checkLocal c4402M c4402S 1) c4402tl.values = true := by
  decide +kernel
theorem c4402tr_closed : every (GhostNGram.checkLocal c4402M c4402S 1) c4402tr.values = true := by
  decide +kernel
theorem c4402t_closed : every (GhostNGram.checkLocal c4402M c4402S 1) c4402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4402tl c4402tr (by decide +kernel) c4402tl_closed c4402tr_closed
noncomputable def c4402 : VerifiedNonhalting4 := ⟨c4402M,
  GhostNGram.check_neverHalts c4402M c4402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4402t_closed)⟩
noncomputable def c4403M : Machine 4 := unpackMachine4 14115837457
noncomputable def c4403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f1c3c7c3d33f3cfc00c3c30f0f3c31
noncomputable def c4403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff30f8cff000b002f00bcff
noncomputable def c4403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4403tl c4403tr
noncomputable def c4403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4403t⟩
theorem c4403tl_closed : every (GhostNGram.checkLocal c4403M c4403S 1) c4403tl.values = true := by
  decide +kernel
theorem c4403tr_closed : every (GhostNGram.checkLocal c4403M c4403S 1) c4403tr.values = true := by
  decide +kernel
theorem c4403t_closed : every (GhostNGram.checkLocal c4403M c4403S 1) c4403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4403tl c4403tr (by decide +kernel) c4403tl_closed c4403tr_closed
noncomputable def c4403 : VerifiedNonhalting4 := ⟨c4403M,
  GhostNGram.check_neverHalts c4403M c4403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4403t_closed)⟩
noncomputable def c4404M : Machine 4 := unpackMachine4 14116317457
noncomputable def c4404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3f3c3103c7c3c00c3c3030f0cfc
noncomputable def c4404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3f7c0230fbcff
noncomputable def c4404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4404tl c4404tr
noncomputable def c4404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4404t⟩
theorem c4404tl_closed : every (GhostNGram.checkLocal c4404M c4404S 1) c4404tl.values = true := by
  decide +kernel
theorem c4404tr_closed : every (GhostNGram.checkLocal c4404M c4404S 1) c4404tr.values = true := by
  decide +kernel
theorem c4404t_closed : every (GhostNGram.checkLocal c4404M c4404S 1) c4404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4404tl c4404tr (by decide +kernel) c4404tl_closed c4404tr_closed
noncomputable def c4404 : VerifiedNonhalting4 := ⟨c4404M,
  GhostNGram.check_neverHalts c4404M c4404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4404t_closed)⟩
noncomputable def c4405M : Machine 4 := unpackMachine4 14116477457
noncomputable def c4405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3103c4c3df0f0cfc00c3c3030f3cfc
noncomputable def c4405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff3f7c0230f8cff
noncomputable def c4405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4405tl c4405tr
noncomputable def c4405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4405t⟩
theorem c4405tl_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405tl.values = true := by
  decide +kernel
theorem c4405tr_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405tr.values = true := by
  decide +kernel
theorem c4405t_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4405tl c4405tr (by decide +kernel) c4405tl_closed c4405tr_closed
noncomputable def c4405 : VerifiedNonhalting4 := ⟨c4405M,
  GhostNGram.check_neverHalts c4405M c4405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4405t_closed)⟩
noncomputable def c4406M : Machine 4 := unpackMachine4 14116637457
noncomputable def c4406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c4406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff008c3ef0fbcff
noncomputable def c4406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4406tl c4406tr
noncomputable def c4406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4406t⟩
theorem c4406tl_closed : every (GhostNGram.checkLocal c4406M c4406S 1) c4406tl.values = true := by
  decide +kernel
theorem c4406tr_closed : every (GhostNGram.checkLocal c4406M c4406S 1) c4406tr.values = true := by
  decide +kernel
theorem c4406t_closed : every (GhostNGram.checkLocal c4406M c4406S 1) c4406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4406tl c4406tr (by decide +kernel) c4406tl_closed c4406tr_closed
noncomputable def c4406 : VerifiedNonhalting4 := ⟨c4406M,
  GhostNGram.check_neverHalts c4406M c4406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4406t_closed)⟩
noncomputable def c4407M : Machine 4 := unpackMachine4 14116797457
noncomputable def c4407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c4407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff008c3e30fccff
noncomputable def c4407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4407tl c4407tr
noncomputable def c4407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4407t⟩
theorem c4407tl_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407tl.values = true := by
  decide +kernel
theorem c4407tr_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407tr.values = true := by
  decide +kernel
theorem c4407t_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4407tl c4407tr (by decide +kernel) c4407tl_closed c4407tr_closed
noncomputable def c4407 : VerifiedNonhalting4 := ⟨c4407M,
  GhostNGram.check_neverHalts c4407M c4407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4407t_closed)⟩
noncomputable def c4408M : Machine 4 := unpackMachine4 14117117457
noncomputable def c4408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c3c30f0f3cfc
noncomputable def c4408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3f7c3230fbcff
noncomputable def c4408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4408tl c4408tr
noncomputable def c4408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4408t⟩
theorem c4408tl_closed : every (GhostNGram.checkLocal c4408M c4408S 1) c4408tl.values = true := by
  decide +kernel
theorem c4408tr_closed : every (GhostNGram.checkLocal c4408M c4408S 1) c4408tr.values = true := by
  decide +kernel
theorem c4408t_closed : every (GhostNGram.checkLocal c4408M c4408S 1) c4408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4408tl c4408tr (by decide +kernel) c4408tl_closed c4408tr_closed
noncomputable def c4408 : VerifiedNonhalting4 := ⟨c4408M,
  GhostNGram.check_neverHalts c4408M c4408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4408t_closed)⟩
noncomputable def c4409M : Machine 4 := unpackMachine4 14117277457
noncomputable def c4409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c3c30f0f3cfc
noncomputable def c4409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3f7c3230fbcff
noncomputable def c4409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4409tl c4409tr
noncomputable def c4409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4409t⟩
theorem c4409tl_closed : every (GhostNGram.checkLocal c4409M c4409S 1) c4409tl.values = true := by
  decide +kernel
theorem c4409tr_closed : every (GhostNGram.checkLocal c4409M c4409S 1) c4409tr.values = true := by
  decide +kernel
theorem c4409t_closed : every (GhostNGram.checkLocal c4409M c4409S 1) c4409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4409tl c4409tr (by decide +kernel) c4409tl_closed c4409tr_closed
noncomputable def c4409 : VerifiedNonhalting4 := ⟨c4409M,
  GhostNGram.check_neverHalts c4409M c4409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4409t_closed)⟩
noncomputable def c4410M : Machine 4 := unpackMachine4 14117437457
noncomputable def c4410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c3c30f0f3cfc
noncomputable def c4410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3f7c3230fbcff
noncomputable def c4410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4410tl c4410tr
noncomputable def c4410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4410t⟩
theorem c4410tl_closed : every (GhostNGram.checkLocal c4410M c4410S 1) c4410tl.values = true := by
  decide +kernel
theorem c4410tr_closed : every (GhostNGram.checkLocal c4410M c4410S 1) c4410tr.values = true := by
  decide +kernel
theorem c4410t_closed : every (GhostNGram.checkLocal c4410M c4410S 1) c4410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4410tl c4410tr (by decide +kernel) c4410tl_closed c4410tr_closed
noncomputable def c4410 : VerifiedNonhalting4 := ⟨c4410M,
  GhostNGram.check_neverHalts c4410M c4410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4410t_closed)⟩
noncomputable def c4411M : Machine 4 := unpackMachine4 14117917457
noncomputable def c4411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c3c30f0f3cfc
noncomputable def c4411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3f7c3230fbcff
noncomputable def c4411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4411tl c4411tr
noncomputable def c4411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4411t⟩
theorem c4411tl_closed : every (GhostNGram.checkLocal c4411M c4411S 1) c4411tl.values = true := by
  decide +kernel
theorem c4411tr_closed : every (GhostNGram.checkLocal c4411M c4411S 1) c4411tr.values = true := by
  decide +kernel
theorem c4411t_closed : every (GhostNGram.checkLocal c4411M c4411S 1) c4411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4411tl c4411tr (by decide +kernel) c4411tl_closed c4411tr_closed
noncomputable def c4411 : VerifiedNonhalting4 := ⟨c4411M,
  GhostNGram.check_neverHalts c4411M c4411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4411t_closed)⟩
noncomputable def c4412M : Machine 4 := unpackMachine4 14118077457
noncomputable def c4412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c3c30f0f3cfc
noncomputable def c4412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3f7c3230fbcff
noncomputable def c4412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4412tl c4412tr
noncomputable def c4412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4412t⟩
theorem c4412tl_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412tl.values = true := by
  decide +kernel
theorem c4412tr_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412tr.values = true := by
  decide +kernel
theorem c4412t_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4412tl c4412tr (by decide +kernel) c4412tl_closed c4412tr_closed
noncomputable def c4412 : VerifiedNonhalting4 := ⟨c4412M,
  GhostNGram.check_neverHalts c4412M c4412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4412t_closed)⟩
noncomputable def c4413M : Machine 4 := unpackMachine4 14118237457
noncomputable def c4413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c4413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfef0c8c3e33f8cff
noncomputable def c4413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4413tl c4413tr
noncomputable def c4413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4413t⟩
theorem c4413tl_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413tl.values = true := by
  decide +kernel
theorem c4413tr_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413tr.values = true := by
  decide +kernel
theorem c4413t_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4413tl c4413tr (by decide +kernel) c4413tl_closed c4413tr_closed
noncomputable def c4413 : VerifiedNonhalting4 := ⟨c4413M,
  GhostNGram.check_neverHalts c4413M c4413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4413t_closed)⟩
noncomputable def c4414M : Machine 4 := unpackMachine4 14118397457
noncomputable def c4414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c3c30f0f3cfc
noncomputable def c4414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3f7c3230fbcff
noncomputable def c4414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4414tl c4414tr
noncomputable def c4414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4414t⟩
theorem c4414tl_closed : every (GhostNGram.checkLocal c4414M c4414S 1) c4414tl.values = true := by
  decide +kernel
theorem c4414tr_closed : every (GhostNGram.checkLocal c4414M c4414S 1) c4414tr.values = true := by
  decide +kernel
theorem c4414t_closed : every (GhostNGram.checkLocal c4414M c4414S 1) c4414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4414tl c4414tr (by decide +kernel) c4414tl_closed c4414tr_closed
noncomputable def c4414 : VerifiedNonhalting4 := ⟨c4414M,
  GhostNGram.check_neverHalts c4414M c4414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4414t_closed)⟩
noncomputable def c4415M : Machine 4 := unpackMachine4 14115357477
noncomputable def c4415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff30fbc3e0ffc0f133f4cfc00c3c30f3f3cfd
noncomputable def c4415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4415t⟩
theorem c4415t_closed : every (GhostNGram.checkLocal c4415M c4415S 1) c4415t.values = true := by
  decide +kernel
noncomputable def c4415 : VerifiedNonhalting4 := ⟨c4415M,
  GhostNGram.check_neverHalts c4415M c4415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4415t_closed)⟩
noncomputable def c4416M : Machine 4 := unpackMachine4 14115357497
noncomputable def c4416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff30fbc3f0ffc0f133f4cfc00c3c30f3f3cfd
noncomputable def c4416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4416t⟩
theorem c4416t_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416t.values = true := by
  decide +kernel
noncomputable def c4416 : VerifiedNonhalting4 := ⟨c4416M,
  GhostNGram.check_neverHalts c4416M c4416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4416t_closed)⟩
noncomputable def c4417M : Machine 4 := unpackMachine4 14115357537
noncomputable def c4417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccfe3ff8cfd03c43f130f8ffcf3f03fcf0f0030f0c03f033f3ffc
noncomputable def c4417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4417t⟩
theorem c4417t_closed : every (GhostNGram.checkLocal c4417M c4417S 1) c4417t.values = true := by
  decide +kernel
noncomputable def c4417 : VerifiedNonhalting4 := ⟨c4417M,
  GhostNGram.check_neverHalts c4417M c4417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4417t_closed)⟩
noncomputable def c4418M : Machine 4 := unpackMachine4 14115357577
noncomputable def c4418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e0ff80f100c3c3033f0cfd
noncomputable def c4418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4418t⟩
theorem c4418t_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418t.values = true := by
  decide +kernel
noncomputable def c4418 : VerifiedNonhalting4 := ⟨c4418M,
  GhostNGram.check_neverHalts c4418M c4418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4418t_closed)⟩
noncomputable def c4419M : Machine 4 := unpackMachine4 14115357597
noncomputable def c4419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff33f4c3e33f0030f0c00f1
noncomputable def c4419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4419t⟩
theorem c4419t_closed : every (GhostNGram.checkLocal c4419M c4419S 1) c4419t.values = true := by
  decide +kernel
noncomputable def c4419 : VerifiedNonhalting4 := ⟨c4419M,
  GhostNGram.check_neverHalts c4419M c4419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4419t_closed)⟩
noncomputable def c4420M : Machine 4 := unpackMachine4 15395357217
noncomputable def c4420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f83ff03c4030f0c0cfd
noncomputable def c4420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4420t⟩
theorem c4420t_closed : every (GhostNGram.checkLocal c4420M c4420S 1) c4420t.values = true := by
  decide +kernel
noncomputable def c4420 : VerifiedNonhalting4 := ⟨c4420M,
  GhostNGram.check_neverHalts c4420M c4420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4420t_closed)⟩
noncomputable def c4421M : Machine 4 := unpackMachine4 16675357237
noncomputable def c4421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfe30fbc3ef3f8cfd33c7cf1f030030c0c3c3003c7cfd
noncomputable def c4421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4421t⟩
theorem c4421t_closed : every (GhostNGram.checkLocal c4421M c4421S 1) c4421t.values = true := by
  decide +kernel
noncomputable def c4421 : VerifiedNonhalting4 := ⟨c4421M,
  GhostNGram.check_neverHalts c4421M c4421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4421t_closed)⟩
noncomputable def c4422M : Machine 4 := unpackMachine4 16675517257
noncomputable def c4422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f133c7cf1f03303100c3030f0c00f1
noncomputable def c4422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfe3008c3ef0fbcfe
noncomputable def c4422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4422tl c4422tr
noncomputable def c4422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4422t⟩
theorem c4422tl_closed : every (GhostNGram.checkLocal c4422M c4422S 1) c4422tl.values = true := by
  decide +kernel
theorem c4422tr_closed : every (GhostNGram.checkLocal c4422M c4422S 1) c4422tr.values = true := by
  decide +kernel
theorem c4422t_closed : every (GhostNGram.checkLocal c4422M c4422S 1) c4422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4422tl c4422tr (by decide +kernel) c4422tl_closed c4422tr_closed
noncomputable def c4422 : VerifiedNonhalting4 := ⟨c4422M,
  GhostNGram.check_neverHalts c4422M c4422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4422t_closed)⟩
noncomputable def c4423M : Machine 4 := unpackMachine4 16675677257
noncomputable def c4423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcfe30f8cfe0fffcfdc3c4cfdc0c4030f0c3c0c03c4c02
noncomputable def c4423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4423t⟩
theorem c4423t_closed : every (GhostNGram.checkLocal c4423M c4423S 1) c4423t.values = true := by
  decide +kernel
noncomputable def c4423 : VerifiedNonhalting4 := ⟨c4423M,
  GhostNGram.check_neverHalts c4423M c4423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4423t_closed)⟩
noncomputable def c4424M : Machine 4 := unpackMachine4 16675837257
noncomputable def c4424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c4cfdf3f703100c3c30f0300f1
noncomputable def c4424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfe3008c3e33f83ff
noncomputable def c4424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c4424tl c4424tr
noncomputable def c4424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4424t⟩
theorem c4424tl_closed : every (GhostNGram.checkLocal c4424M c4424S 1) c4424tl.values = true := by
  decide +kernel
theorem c4424tr_closed : every (GhostNGram.checkLocal c4424M c4424S 1) c4424tr.values = true := by
  decide +kernel
theorem c4424t_closed : every (GhostNGram.checkLocal c4424M c4424S 1) c4424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c4424tl c4424tr (by decide +kernel) c4424tl_closed c4424tr_closed
noncomputable def c4424 : VerifiedNonhalting4 := ⟨c4424M,
  GhostNGram.check_neverHalts c4424M c4424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4424t_closed)⟩
noncomputable def c4425M : Machine 4 := unpackMachine4 16676317257
noncomputable def c4425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c700c00c3c300033c0c
noncomputable def c4425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfef3f4c0230fbcfe
noncomputable def c4425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4425tl c4425tr
noncomputable def c4425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4425t⟩
theorem c4425tl_closed : every (GhostNGram.checkLocal c4425M c4425S 1) c4425tl.values = true := by
  decide +kernel
theorem c4425tr_closed : every (GhostNGram.checkLocal c4425M c4425S 1) c4425tr.values = true := by
  decide +kernel
theorem c4425t_closed : every (GhostNGram.checkLocal c4425M c4425S 1) c4425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4425tl c4425tr (by decide +kernel) c4425tl_closed c4425tr_closed
noncomputable def c4425 : VerifiedNonhalting4 := ⟨c4425M,
  GhostNGram.check_neverHalts c4425M c4425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4425t_closed)⟩
noncomputable def c4426M : Machine 4 := unpackMachine4 16676797257
noncomputable def c4426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c3c4cfdf3f703100c3c30f0300f1
noncomputable def c4426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff03f33fbcfe00fc3ff
noncomputable def c4426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4426tl c4426tr
noncomputable def c4426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4426t⟩
theorem c4426tl_closed : every (GhostNGram.checkLocal c4426M c4426S 1) c4426tl.values = true := by
  decide +kernel
theorem c4426tr_closed : every (GhostNGram.checkLocal c4426M c4426S 1) c4426tr.values = true := by
  decide +kernel
theorem c4426t_closed : every (GhostNGram.checkLocal c4426M c4426S 1) c4426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4426tl c4426tr (by decide +kernel) c4426tl_closed c4426tr_closed
noncomputable def c4426 : VerifiedNonhalting4 := ⟨c4426M,
  GhostNGram.check_neverHalts c4426M c4426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4426t_closed)⟩
noncomputable def c4427M : Machine 4 := unpackMachine4 16677117257
noncomputable def c4427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcfe30f8cfe0fffcfdc3c4cfdc0c4030f0c3c0c03c4c32
noncomputable def c4427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4427t⟩
theorem c4427t_closed : every (GhostNGram.checkLocal c4427M c4427S 1) c4427t.values = true := by
  decide +kernel
noncomputable def c4427 : VerifiedNonhalting4 := ⟨c4427M,
  GhostNGram.check_neverHalts c4427M c4427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4427t_closed)⟩
noncomputable def c4428M : Machine 4 := unpackMachine4 16677277257
noncomputable def c4428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f703100c3c30f033c31
noncomputable def c4428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfef0c8c3e33f83ff
noncomputable def c4428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4428tl c4428tr
noncomputable def c4428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4428t⟩
theorem c4428tl_closed : every (GhostNGram.checkLocal c4428M c4428S 1) c4428tl.values = true := by
  decide +kernel
theorem c4428tr_closed : every (GhostNGram.checkLocal c4428M c4428S 1) c4428tr.values = true := by
  decide +kernel
theorem c4428t_closed : every (GhostNGram.checkLocal c4428M c4428S 1) c4428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4428tl c4428tr (by decide +kernel) c4428tl_closed c4428tr_closed
noncomputable def c4428 : VerifiedNonhalting4 := ⟨c4428M,
  GhostNGram.check_neverHalts c4428M c4428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4428t_closed)⟩
noncomputable def c4429M : Machine 4 := unpackMachine4 16677437257
noncomputable def c4429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f703100c3c30f0300f1
noncomputable def c4429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfef0c8c3e33f83ff
noncomputable def c4429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4429tl c4429tr
noncomputable def c4429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4429t⟩
theorem c4429tl_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429tl.values = true := by
  decide +kernel
theorem c4429tr_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429tr.values = true := by
  decide +kernel
theorem c4429t_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4429tl c4429tr (by decide +kernel) c4429tl_closed c4429tr_closed
noncomputable def c4429 : VerifiedNonhalting4 := ⟨c4429M,
  GhostNGram.check_neverHalts c4429M c4429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4429t_closed)⟩
noncomputable def c4430M : Machine 4 := unpackMachine4 16678237257
noncomputable def c4430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f7c0c00c3c303033031
noncomputable def c4430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfe30f80fec3fbcfe
noncomputable def c4430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4430tl c4430tr
noncomputable def c4430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4430t⟩
theorem c4430tl_closed : every (GhostNGram.checkLocal c4430M c4430S 1) c4430tl.values = true := by
  decide +kernel
theorem c4430tr_closed : every (GhostNGram.checkLocal c4430M c4430S 1) c4430tr.values = true := by
  decide +kernel
theorem c4430t_closed : every (GhostNGram.checkLocal c4430M c4430S 1) c4430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4430tl c4430tr (by decide +kernel) c4430tl_closed c4430tr_closed
noncomputable def c4430 : VerifiedNonhalting4 := ⟨c4430M,
  GhostNGram.check_neverHalts c4430M c4430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4430t_closed)⟩
noncomputable def c4431M : Machine 4 := unpackMachine4 16678397257
noncomputable def c4431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f703100c3c30f0300f1
noncomputable def c4431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff33fbcfe03fc3ff
noncomputable def c4431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4431tl c4431tr
noncomputable def c4431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4431t⟩
theorem c4431tl_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431tl.values = true := by
  decide +kernel
theorem c4431tr_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431tr.values = true := by
  decide +kernel
theorem c4431t_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4431tl c4431tr (by decide +kernel) c4431tl_closed c4431tr_closed
noncomputable def c4431 : VerifiedNonhalting4 := ⟨c4431M,
  GhostNGram.check_neverHalts c4431M c4431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4431t_closed)⟩
noncomputable def c4432M : Machine 4 := unpackMachine4 16675517277
noncomputable def c4432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3f8c3e33f83fff3f70f133f7c0c00c3c3003c7002
noncomputable def c4432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4432t⟩
theorem c4432t_closed : every (GhostNGram.checkLocal c4432M c4432S 1) c4432t.values = true := by
  decide +kernel
noncomputable def c4432 : VerifiedNonhalting4 := ⟨c4432M,
  GhostNGram.check_neverHalts c4432M c4432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4432t_closed)⟩
noncomputable def c4433M : Machine 4 := unpackMachine4 16675677277
noncomputable def c4433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f403100c3c30f033031
noncomputable def c4433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfe3008c3e33f83ff
noncomputable def c4433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c4433tl c4433tr
noncomputable def c4433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4433t⟩
theorem c4433tl_closed : every (GhostNGram.checkLocal c4433M c4433S 1) c4433tl.values = true := by
  decide +kernel
theorem c4433tr_closed : every (GhostNGram.checkLocal c4433M c4433S 1) c4433tr.values = true := by
  decide +kernel
theorem c4433t_closed : every (GhostNGram.checkLocal c4433M c4433S 1) c4433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c4433tl c4433tr (by decide +kernel) c4433tl_closed c4433tr_closed
noncomputable def c4433 : VerifiedNonhalting4 := ⟨c4433M,
  GhostNGram.check_neverHalts c4433M c4433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4433t_closed)⟩
noncomputable def c4434M : Machine 4 := unpackMachine4 16675837277
noncomputable def c4434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcfe30f8cfe0ffc00233f7cfd03c4030f0c3c0cc3c7002
noncomputable def c4434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4434t⟩
theorem c4434t_closed : every (GhostNGram.checkLocal c4434M c4434S 1) c4434t.values = true := by
  decide +kernel
noncomputable def c4434 : VerifiedNonhalting4 := ⟨c4434M,
  GhostNGram.check_neverHalts c4434M c4434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4434t_closed)⟩
noncomputable def c4435M : Machine 4 := unpackMachine4 16676317277
noncomputable def c4435t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0008303e0c3f800f1000c0f0303c03030fd
noncomputable def c4435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c4435t⟩
theorem c4435t_closed : every (GhostNGram.checkLocal c4435M c4435S 2) c4435t.values = true := by
  decide +kernel
noncomputable def c4435 : VerifiedNonhalting4 := ⟨c4435M,
  GhostNGram.check_neverHalts c4435M c4435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4435t_closed)⟩
noncomputable def c4436M : Machine 4 := unpackMachine4 16676477277
noncomputable def c4436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc008c3df0f4cfd30c7c3100c3c30f0300f1
noncomputable def c4436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff3f80ff30fbc3e33f8cff
noncomputable def c4436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c4436tl c4436tr
noncomputable def c4436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4436t⟩
theorem c4436tl_closed : every (GhostNGram.checkLocal c4436M c4436S 1) c4436tl.values = true := by
  decide +kernel
theorem c4436tr_closed : every (GhostNGram.checkLocal c4436M c4436S 1) c4436tr.values = true := by
  decide +kernel
theorem c4436t_closed : every (GhostNGram.checkLocal c4436M c4436S 1) c4436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c4436tl c4436tr (by decide +kernel) c4436tl_closed c4436tr_closed
noncomputable def c4436 : VerifiedNonhalting4 := ⟨c4436M,
  GhostNGram.check_neverHalts c4436M c4436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4436t_closed)⟩
noncomputable def c4437M : Machine 4 := unpackMachine4 16676637277
noncomputable def c4437t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcf0020c0f830fe003c430fd000c0f0303c033c002
noncomputable def c4437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c4437t⟩
theorem c4437t_closed : every (GhostNGram.checkLocal c4437M c4437S 2) c4437t.values = true := by
  decide +kernel
noncomputable def c4437 : VerifiedNonhalting4 := ⟨c4437M,
  GhostNGram.check_neverHalts c4437M c4437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4437t_closed)⟩
noncomputable def c4438M : Machine 4 := unpackMachine4 16677277277
noncomputable def c4438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c30f033c31
noncomputable def c4438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfef0c8c3e33f83ff
noncomputable def c4438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4438tl c4438tr
noncomputable def c4438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4438t⟩
theorem c4438tl_closed : every (GhostNGram.checkLocal c4438M c4438S 1) c4438tl.values = true := by
  decide +kernel
theorem c4438tr_closed : every (GhostNGram.checkLocal c4438M c4438S 1) c4438tr.values = true := by
  decide +kernel
theorem c4438t_closed : every (GhostNGram.checkLocal c4438M c4438S 1) c4438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4438tl c4438tr (by decide +kernel) c4438tl_closed c4438tr_closed
noncomputable def c4438 : VerifiedNonhalting4 := ⟨c4438M,
  GhostNGram.check_neverHalts c4438M c4438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4438t_closed)⟩
noncomputable def c4439M : Machine 4 := unpackMachine4 16677437277
noncomputable def c4439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfdf3f40f100c3c30f0330f1
noncomputable def c4439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfef0c8c3e33f83ff
noncomputable def c4439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4439tl c4439tr
noncomputable def c4439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4439t⟩
theorem c4439tl_closed : every (GhostNGram.checkLocal c4439M c4439S 1) c4439tl.values = true := by
  decide +kernel
theorem c4439tr_closed : every (GhostNGram.checkLocal c4439M c4439S 1) c4439tr.values = true := by
  decide +kernel
theorem c4439t_closed : every (GhostNGram.checkLocal c4439M c4439S 1) c4439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4439tl c4439tr (by decide +kernel) c4439tl_closed c4439tr_closed
noncomputable def c4439 : VerifiedNonhalting4 := ⟨c4439M,
  GhostNGram.check_neverHalts c4439M c4439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4439t_closed)⟩
noncomputable def c4440M : Machine 4 := unpackMachine4 16678077277
noncomputable def c4440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfe30fbc3ef3fbcfdf3c4cfd03c4030f0c3c0c33c7032
noncomputable def c4440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4440t⟩
theorem c4440t_closed : every (GhostNGram.checkLocal c4440M c4440S 1) c4440t.values = true := by
  decide +kernel
noncomputable def c4440 : VerifiedNonhalting4 := ⟨c4440M,
  GhostNGram.check_neverHalts c4440M c4440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4440t_closed)⟩
noncomputable def c4441M : Machine 4 := unpackMachine4 16739357297
noncomputable def c4441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc00ccfef3f83fff3f70f133f7c0c00c3c3003c4c3e
noncomputable def c4441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4441t⟩
theorem c4441t_closed : every (GhostNGram.checkLocal c4441M c4441S 1) c4441t.values = true := by
  decide +kernel
noncomputable def c4441 : VerifiedNonhalting4 := ⟨c4441M,
  GhostNGram.check_neverHalts c4441M c4441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4441t_closed)⟩
noncomputable def c4442M : Machine 4 := unpackMachine4 16931357297
noncomputable def c4442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fff003f3f80030ffcc3e33f7cfd03c4030f0c3c0cc3c4cfe
noncomputable def c4442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4442t⟩
theorem c4442t_closed : every (GhostNGram.checkLocal c4442M c4442S 1) c4442t.values = true := by
  decide +kernel
noncomputable def c4442 : VerifiedNonhalting4 := ⟨c4442M,
  GhostNGram.check_neverHalts c4442M c4442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4442t_closed)⟩
noncomputable def c4443M : Machine 4 := unpackMachine4 17059357297
noncomputable def c4443t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff0c0f830fef000c00f1000c0f0303c03030fd
noncomputable def c4443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c4443t⟩
theorem c4443t_closed : every (GhostNGram.checkLocal c4443M c4443S 2) c4443t.values = true := by
  decide +kernel
noncomputable def c4443 : VerifiedNonhalting4 := ⟨c4443M,
  GhostNGram.check_neverHalts c4443M c4443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4443t_closed)⟩
noncomputable def c4444M : Machine 4 := unpackMachine4 17571357297
noncomputable def c4444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cfdf3f40f100c3c30f0330f1
noncomputable def c4444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffc33f3fb03330cc3ff
noncomputable def c4444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4444tl c4444tr
noncomputable def c4444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4444t⟩
theorem c4444tl_closed : every (GhostNGram.checkLocal c4444M c4444S 1) c4444tl.values = true := by
  decide +kernel
theorem c4444tr_closed : every (GhostNGram.checkLocal c4444M c4444S 1) c4444tr.values = true := by
  decide +kernel
theorem c4444t_closed : every (GhostNGram.checkLocal c4444M c4444S 1) c4444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4444tl c4444tr (by decide +kernel) c4444tl_closed c4444tr_closed
noncomputable def c4444 : VerifiedNonhalting4 := ⟨c4444M,
  GhostNGram.check_neverHalts c4444M c4444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4444t_closed)⟩
noncomputable def c4445M : Machine 4 := unpackMachine4 17763357297
noncomputable def c4445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcfef0f8cfec0cfcfdf3c4cfd03c4030f0c3c0c33c4c3e
noncomputable def c4445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4445t⟩
theorem c4445t_closed : every (GhostNGram.checkLocal c4445M c4445S 1) c4445t.values = true := by
  decide +kernel
noncomputable def c4445 : VerifiedNonhalting4 := ⟨c4445M,
  GhostNGram.check_neverHalts c4445M c4445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4445t_closed)⟩
noncomputable def c4446M : Machine 4 := unpackMachine4 17891357297
noncomputable def c4446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33cfcfec0cfcf330f8cfdf3f7c0c00c3c3003c4cfe
noncomputable def c4446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4446t⟩
theorem c4446t_closed : every (GhostNGram.checkLocal c4446M c4446S 1) c4446t.values = true := by
  decide +kernel
noncomputable def c4446 : VerifiedNonhalting4 := ⟨c4446M,
  GhostNGram.check_neverHalts c4446M c4446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4446t_closed)⟩
noncomputable def c4447M : Machine 4 := unpackMachine4 16675357337
noncomputable def c4447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfd30f8cfe3033c0c00c3c3000300f1
noncomputable def c4447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4447t⟩
theorem c4447t_closed : every (GhostNGram.checkLocal c4447M c4447S 1) c4447t.values = true := by
  decide +kernel
noncomputable def c4447 : VerifiedNonhalting4 := ⟨c4447M,
  GhostNGram.check_neverHalts c4447M c4447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4447t_closed)⟩
noncomputable def c4448M : Machine 4 := unpackMachine4 16675357357
noncomputable def c4448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e33f80ff03c4c3d00c3c30f030cfd
noncomputable def c4448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4448t⟩
theorem c4448t_closed : every (GhostNGram.checkLocal c4448M c4448S 1) c4448t.values = true := by
  decide +kernel
noncomputable def c4448 : VerifiedNonhalting4 := ⟨c4448M,
  GhostNGram.check_neverHalts c4448M c4448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4448t_closed)⟩
noncomputable def c4449M : Machine 4 := unpackMachine4 16675357377
noncomputable def c4449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e33f80f100c3c30f030cfd
noncomputable def c4449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4449t⟩
theorem c4449t_closed : every (GhostNGram.checkLocal c4449M c4449S 1) c4449t.values = true := by
  decide +kernel
noncomputable def c4449 : VerifiedNonhalting4 := ⟨c4449M,
  GhostNGram.check_neverHalts c4449M c4449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4449t_closed)⟩
noncomputable def c4450M : Machine 4 := unpackMachine4 16675517397
noncomputable def c4450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd33c7cf133f7c0c00c3030f0c00f1
noncomputable def c4450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fc3ff3fffcfe30fbc3e33f8c3f
noncomputable def c4450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c4450tl c4450tr
noncomputable def c4450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4450t⟩
theorem c4450tl_closed : every (GhostNGram.checkLocal c4450M c4450S 1) c4450tl.values = true := by
  decide +kernel
theorem c4450tr_closed : every (GhostNGram.checkLocal c4450M c4450S 1) c4450tr.values = true := by
  decide +kernel
theorem c4450t_closed : every (GhostNGram.checkLocal c4450M c4450S 1) c4450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c4450tl c4450tr (by decide +kernel) c4450tl_closed c4450tr_closed
noncomputable def c4450 : VerifiedNonhalting4 := ⟨c4450M,
  GhostNGram.check_neverHalts c4450M c4450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4450t_closed)⟩
noncomputable def c4451M : Machine 4 := unpackMachine4 16675677397
noncomputable def c4451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c3c4cfdf3f703100c3c30f0300f1
noncomputable def c4451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcc3f30f8cfef3fbc3f
noncomputable def c4451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c4451tl c4451tr
noncomputable def c4451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4451t⟩
theorem c4451tl_closed : every (GhostNGram.checkLocal c4451M c4451S 1) c4451tl.values = true := by
  decide +kernel
theorem c4451tr_closed : every (GhostNGram.checkLocal c4451M c4451S 1) c4451tr.values = true := by
  decide +kernel
theorem c4451t_closed : every (GhostNGram.checkLocal c4451M c4451S 1) c4451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c4451tl c4451tr (by decide +kernel) c4451tl_closed c4451tr_closed
noncomputable def c4451 : VerifiedNonhalting4 := ⟨c4451M,
  GhostNGram.check_neverHalts c4451M c4451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4451t_closed)⟩
noncomputable def c4452M : Machine 4 := unpackMachine4 16675837397
noncomputable def c4452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300233f7cfd00080f100c3c30f0330f1
noncomputable def c4452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcc3f30f8cfef3fbc3f
noncomputable def c4452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c4452tl c4452tr
noncomputable def c4452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4452t⟩
theorem c4452tl_closed : every (GhostNGram.checkLocal c4452M c4452S 1) c4452tl.values = true := by
  decide +kernel
theorem c4452tr_closed : every (GhostNGram.checkLocal c4452M c4452S 1) c4452tr.values = true := by
  decide +kernel
theorem c4452t_closed : every (GhostNGram.checkLocal c4452M c4452S 1) c4452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c4452tl c4452tr (by decide +kernel) c4452tl_closed c4452tr_closed
noncomputable def c4452 : VerifiedNonhalting4 := ⟨c4452M,
  GhostNGram.check_neverHalts c4452M c4452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4452t_closed)⟩
noncomputable def c4453M : Machine 4 := unpackMachine4 16676477397
noncomputable def c4453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff30f8cfe30fcc3d33f7c0c00c3c3003c7c02
noncomputable def c4453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4453t⟩
theorem c4453t_closed : every (GhostNGram.checkLocal c4453M c4453S 1) c4453t.values = true := by
  decide +kernel
noncomputable def c4453 : VerifiedNonhalting4 := ⟨c4453M,
  GhostNGram.check_neverHalts c4453M c4453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4453t_closed)⟩
noncomputable def c4454M : Machine 4 := unpackMachine4 16676637397
noncomputable def c4454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e33f8c3f03c4cfd00c3c30f033c02
noncomputable def c4454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4454t⟩
theorem c4454t_closed : every (GhostNGram.checkLocal c4454M c4454S 1) c4454t.values = true := by
  decide +kernel
noncomputable def c4454 : VerifiedNonhalting4 := ⟨c4454M,
  GhostNGram.check_neverHalts c4454M c4454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4454t_closed)⟩
noncomputable def c4455M : Machine 4 := unpackMachine4 16676797397
noncomputable def c4455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e33f8c3f03c4cfd00c3c30f033c02
noncomputable def c4455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4455t⟩
theorem c4455t_closed : every (GhostNGram.checkLocal c4455M c4455S 1) c4455t.values = true := by
  decide +kernel
noncomputable def c4455 : VerifiedNonhalting4 := ⟨c4455M,
  GhostNGram.check_neverHalts c4455M c4455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4455t_closed)⟩
noncomputable def c4456M : Machine 4 := unpackMachine4 16677117397
noncomputable def c4456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30fccfef3fbc3ff0c8cfdf3f7c0c00c3c3003c4c3e
noncomputable def c4456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4456t⟩
theorem c4456t_closed : every (GhostNGram.checkLocal c4456M c4456S 1) c4456t.values = true := by
  decide +kernel
noncomputable def c4456 : VerifiedNonhalting4 := ⟨c4456M,
  GhostNGram.check_neverHalts c4456M c4456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4456t_closed)⟩
noncomputable def c4457M : Machine 4 := unpackMachine4 16677277397
noncomputable def c4457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcc3f33fbcfef0ffc3233f7cfdf0c4030f0c3c0c03c4c3e
noncomputable def c4457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4457t⟩
theorem c4457t_closed : every (GhostNGram.checkLocal c4457M c4457S 1) c4457t.values = true := by
  decide +kernel
noncomputable def c4457 : VerifiedNonhalting4 := ⟨c4457M,
  GhostNGram.check_neverHalts c4457M c4457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4457t_closed)⟩
noncomputable def c4458M : Machine 4 := unpackMachine4 16677437397
noncomputable def c4458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30fccfef3fbc3ff0c8cfdf3f7c0c00c3c3003c4c3e
noncomputable def c4458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4458t⟩
theorem c4458t_closed : every (GhostNGram.checkLocal c4458M c4458S 1) c4458t.values = true := by
  decide +kernel
noncomputable def c4458 : VerifiedNonhalting4 := ⟨c4458M,
  GhostNGram.check_neverHalts c4458M c4458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4458t_closed)⟩
noncomputable def c4459M : Machine 4 := unpackMachine4 16678077397
noncomputable def c4459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e33f8c3f03c4cfd00c3c30f033c32
noncomputable def c4459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4459t⟩
theorem c4459t_closed : every (GhostNGram.checkLocal c4459M c4459S 1) c4459t.values = true := by
  decide +kernel
noncomputable def c4459 : VerifiedNonhalting4 := ⟨c4459M,
  GhostNGram.check_neverHalts c4459M c4459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4459t_closed)⟩
noncomputable def c4460M : Machine 4 := unpackMachine4 16678237397
noncomputable def c4460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e33f8c3f03c4cfd00c3c30f033c32
noncomputable def c4460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4460t⟩
theorem c4460t_closed : every (GhostNGram.checkLocal c4460M c4460S 1) c4460t.values = true := by
  decide +kernel
noncomputable def c4460 : VerifiedNonhalting4 := ⟨c4460M,
  GhostNGram.check_neverHalts c4460M c4460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4460t_closed)⟩
noncomputable def c4461M : Machine 4 := unpackMachine4 16678397397
noncomputable def c4461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3f7c3230f80f100c3c30f030cfd
noncomputable def c4461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3f8c3ff0ffcff
noncomputable def c4461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4461tl c4461tr
noncomputable def c4461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4461t⟩
theorem c4461tl_closed : every (GhostNGram.checkLocal c4461M c4461S 1) c4461tl.values = true := by
  decide +kernel
theorem c4461tr_closed : every (GhostNGram.checkLocal c4461M c4461S 1) c4461tr.values = true := by
  decide +kernel
theorem c4461t_closed : every (GhostNGram.checkLocal c4461M c4461S 1) c4461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4461tl c4461tr (by decide +kernel) c4461tl_closed c4461tr_closed
noncomputable def c4461 : VerifiedNonhalting4 := ⟨c4461M,
  GhostNGram.check_neverHalts c4461M c4461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4461t_closed)⟩
noncomputable def c4462M : Machine 4 := unpackMachine4 16675357437
noncomputable def c4462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0ffccfdf3f7c3c00c3c3003c4c3e
noncomputable def c4462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4462t⟩
theorem c4462t_closed : every (GhostNGram.checkLocal c4462M c4462S 1) c4462t.values = true := by
  decide +kernel
noncomputable def c4462 : VerifiedNonhalting4 := ⟨c4462M,
  GhostNGram.check_neverHalts c4462M c4462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4462t_closed)⟩
noncomputable def c4463M : Machine 4 := unpackMachine4 16675517457
noncomputable def c4463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c4cf1f3c7c3c00c3030f0c3c31
noncomputable def c4463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfef008c3ef0fbcfe
noncomputable def c4463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4463tl c4463tr
noncomputable def c4463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4463t⟩
theorem c4463tl_closed : every (GhostNGram.checkLocal c4463M c4463S 1) c4463tl.values = true := by
  decide +kernel
theorem c4463tr_closed : every (GhostNGram.checkLocal c4463M c4463S 1) c4463tr.values = true := by
  decide +kernel
theorem c4463t_closed : every (GhostNGram.checkLocal c4463M c4463S 1) c4463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4463tl c4463tr (by decide +kernel) c4463tl_closed c4463tr_closed
noncomputable def c4463 : VerifiedNonhalting4 := ⟨c4463M,
  GhostNGram.check_neverHalts c4463M c4463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4463t_closed)⟩
noncomputable def c4464M : Machine 4 := unpackMachine4 16675677457
noncomputable def c4464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f703100c3c30f0f3c31
noncomputable def c4464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfef008c3e33f83ff
noncomputable def c4464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c4464tl c4464tr
noncomputable def c4464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4464t⟩
theorem c4464tl_closed : every (GhostNGram.checkLocal c4464M c4464S 1) c4464tl.values = true := by
  decide +kernel
theorem c4464tr_closed : every (GhostNGram.checkLocal c4464M c4464S 1) c4464tr.values = true := by
  decide +kernel
theorem c4464t_closed : every (GhostNGram.checkLocal c4464M c4464S 1) c4464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c4464tl c4464tr (by decide +kernel) c4464tl_closed c4464tr_closed
noncomputable def c4464 : VerifiedNonhalting4 := ⟨c4464M,
  GhostNGram.check_neverHalts c4464M c4464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4464t_closed)⟩
noncomputable def c4465M : Machine 4 := unpackMachine4 16675837457
noncomputable def c4465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c4cfdf3f7c3100c3c30f0f00f1
noncomputable def c4465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfef008c3e33f83ff
noncomputable def c4465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c4465tl c4465tr
noncomputable def c4465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4465t⟩
theorem c4465tl_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465tl.values = true := by
  decide +kernel
theorem c4465tr_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465tr.values = true := by
  decide +kernel
theorem c4465t_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c4465tl c4465tr (by decide +kernel) c4465tl_closed c4465tr_closed
noncomputable def c4465 : VerifiedNonhalting4 := ⟨c4465M,
  GhostNGram.check_neverHalts c4465M c4465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4465t_closed)⟩
noncomputable def c4466M : Machine 4 := unpackMachine4 16676317457
noncomputable def c4466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fbc0230fbcfe33f7c3103c4c3c00c3c30f0f3cfd
noncomputable def c4466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4466t⟩
theorem c4466t_closed : every (GhostNGram.checkLocal c4466M c4466S 1) c4466t.values = true := by
  decide +kernel
noncomputable def c4466 : VerifiedNonhalting4 := ⟨c4466M,
  GhostNGram.check_neverHalts c4466M c4466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4466t_closed)⟩
noncomputable def c4467M : Machine 4 := unpackMachine4 16676477457
noncomputable def c4467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bc3d33f7cfdf0c40f100c3c30f0f0c3d
noncomputable def c4467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0f8cfef3f8cff
noncomputable def c4467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4467tl c4467tr
noncomputable def c4467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4467t⟩
theorem c4467tl_closed : every (GhostNGram.checkLocal c4467M c4467S 1) c4467tl.values = true := by
  decide +kernel
theorem c4467tr_closed : every (GhostNGram.checkLocal c4467M c4467S 1) c4467tr.values = true := by
  decide +kernel
theorem c4467t_closed : every (GhostNGram.checkLocal c4467M c4467S 1) c4467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4467tl c4467tr (by decide +kernel) c4467tl_closed c4467tr_closed
noncomputable def c4467 : VerifiedNonhalting4 := ⟨c4467M,
  GhostNGram.check_neverHalts c4467M c4467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4467t_closed)⟩
noncomputable def c4468M : Machine 4 := unpackMachine4 16676637457
noncomputable def c4468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33f8c3ef0fbcfef3f40f133f7c3c00c3c30f0c7c02
noncomputable def c4468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4468t⟩
theorem c4468t_closed : every (GhostNGram.checkLocal c4468M c4468S 1) c4468t.values = true := by
  decide +kernel
noncomputable def c4468 : VerifiedNonhalting4 := ⟨c4468M,
  GhostNGram.check_neverHalts c4468M c4468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4468t_closed)⟩
noncomputable def c4469M : Machine 4 := unpackMachine4 16676797457
noncomputable def c4469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcc3f33fbcfef0ffc0233f7cfdf0c4030f0c3c3c03c4c3e
noncomputable def c4469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4469t⟩
theorem c4469t_closed : every (GhostNGram.checkLocal c4469M c4469S 1) c4469t.values = true := by
  decide +kernel
noncomputable def c4469 : VerifiedNonhalting4 := ⟨c4469M,
  GhostNGram.check_neverHalts c4469M c4469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4469t_closed)⟩
noncomputable def c4470M : Machine 4 := unpackMachine4 16677117457
noncomputable def c4470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3f8c3e33f83fff3f40f133f7c3c00c3c30f0c7c32
noncomputable def c4470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4470t⟩
theorem c4470t_closed : every (GhostNGram.checkLocal c4470M c4470S 1) c4470t.values = true := by
  decide +kernel
noncomputable def c4470 : VerifiedNonhalting4 := ⟨c4470M,
  GhostNGram.check_neverHalts c4470M c4470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4470t_closed)⟩
noncomputable def c4471M : Machine 4 := unpackMachine4 16677277457
noncomputable def c4471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3f8c3e33f83fff3f40f133f7c3c00c3c30f0c7c32
noncomputable def c4471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4471t⟩
theorem c4471t_closed : every (GhostNGram.checkLocal c4471M c4471S 1) c4471t.values = true := by
  decide +kernel
noncomputable def c4471 : VerifiedNonhalting4 := ⟨c4471M,
  GhostNGram.check_neverHalts c4471M c4471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4471t_closed)⟩
noncomputable def c4472M : Machine 4 := unpackMachine4 16677437457
noncomputable def c4472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3f8c3e33f83fff3f40f133f7c3c00c3c30f0c7c32
noncomputable def c4472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4472t⟩
theorem c4472t_closed : every (GhostNGram.checkLocal c4472M c4472S 1) c4472t.values = true := by
  decide +kernel
noncomputable def c4472 : VerifiedNonhalting4 := ⟨c4472M,
  GhostNGram.check_neverHalts c4472M c4472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4472t_closed)⟩
noncomputable def c4473M : Machine 4 := unpackMachine4 16677917457
noncomputable def c4473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1f0f4cfd33f3cfc00c3c30f0f3c31
noncomputable def c4473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfe30fbc3e33f8cff
noncomputable def c4473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4473tl c4473tr
noncomputable def c4473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4473t⟩
theorem c4473tl_closed : every (GhostNGram.checkLocal c4473M c4473S 1) c4473tl.values = true := by
  decide +kernel
theorem c4473tr_closed : every (GhostNGram.checkLocal c4473M c4473S 1) c4473tr.values = true := by
  decide +kernel
theorem c4473t_closed : every (GhostNGram.checkLocal c4473M c4473S 1) c4473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4473tl c4473tr (by decide +kernel) c4473tl_closed c4473tr_closed
noncomputable def c4473 : VerifiedNonhalting4 := ⟨c4473M,
  GhostNGram.check_neverHalts c4473M c4473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4473t_closed)⟩
noncomputable def c4474M : Machine 4 := unpackMachine4 16678077457
noncomputable def c4474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3f8c3e33f83fff3f40f133f7c3c00c3c30f0c7c32
noncomputable def c4474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4474t⟩
theorem c4474t_closed : every (GhostNGram.checkLocal c4474M c4474S 1) c4474t.values = true := by
  decide +kernel
noncomputable def c4474 : VerifiedNonhalting4 := ⟨c4474M,
  GhostNGram.check_neverHalts c4474M c4474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4474t_closed)⟩
noncomputable def c4475M : Machine 4 := unpackMachine4 16678237457
noncomputable def c4475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3f8c3e33f83fff3f40f133f7c3c00c3c30f0c7c32
noncomputable def c4475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4475t⟩
theorem c4475t_closed : every (GhostNGram.checkLocal c4475M c4475S 1) c4475t.values = true := by
  decide +kernel
noncomputable def c4475 : VerifiedNonhalting4 := ⟨c4475M,
  GhostNGram.check_neverHalts c4475M c4475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4475t_closed)⟩
noncomputable def c4476M : Machine 4 := unpackMachine4 16678397457
noncomputable def c4476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfdf3f7c3100c3c30f0f00f1
noncomputable def c4476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c4476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4476tl c4476tr
noncomputable def c4476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4476t⟩
theorem c4476tl_closed : every (GhostNGram.checkLocal c4476M c4476S 1) c4476tl.values = true := by
  decide +kernel
theorem c4476tr_closed : every (GhostNGram.checkLocal c4476M c4476S 1) c4476tr.values = true := by
  decide +kernel
theorem c4476t_closed : every (GhostNGram.checkLocal c4476M c4476S 1) c4476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4476tl c4476tr (by decide +kernel) c4476tl_closed c4476tr_closed
noncomputable def c4476 : VerifiedNonhalting4 := ⟨c4476M,
  GhostNGram.check_neverHalts c4476M c4476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4476t_closed)⟩
noncomputable def c4477M : Machine 4 := unpackMachine4 16675517477
noncomputable def c4477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4cf1f3c7c3c00c3030f0c00f1
noncomputable def c4477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfef008c3ef0fbcfe
noncomputable def c4477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4477tl c4477tr
noncomputable def c4477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4477t⟩
theorem c4477tl_closed : every (GhostNGram.checkLocal c4477M c4477S 1) c4477tl.values = true := by
  decide +kernel
theorem c4477tr_closed : every (GhostNGram.checkLocal c4477M c4477S 1) c4477tr.values = true := by
  decide +kernel
theorem c4477t_closed : every (GhostNGram.checkLocal c4477M c4477S 1) c4477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4477tl c4477tr (by decide +kernel) c4477tl_closed c4477tr_closed
noncomputable def c4477 : VerifiedNonhalting4 := ⟨c4477M,
  GhostNGram.check_neverHalts c4477M c4477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4477t_closed)⟩
noncomputable def c4478M : Machine 4 := unpackMachine4 16675677477
noncomputable def c4478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f703100c3c30f0f00f1
noncomputable def c4478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfef008c3e33f83ff
noncomputable def c4478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c4478tl c4478tr
noncomputable def c4478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4478t⟩
theorem c4478tl_closed : every (GhostNGram.checkLocal c4478M c4478S 1) c4478tl.values = true := by
  decide +kernel
theorem c4478tr_closed : every (GhostNGram.checkLocal c4478M c4478S 1) c4478tr.values = true := by
  decide +kernel
theorem c4478t_closed : every (GhostNGram.checkLocal c4478M c4478S 1) c4478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c4478tl c4478tr (by decide +kernel) c4478tl_closed c4478tr_closed
noncomputable def c4478 : VerifiedNonhalting4 := ⟨c4478M,
  GhostNGram.check_neverHalts c4478M c4478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4478t_closed)⟩
noncomputable def c4479M : Machine 4 := unpackMachine4 16675837477
noncomputable def c4479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x8cfdf3f40f100c3c30f0f30f1
noncomputable def c4479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfef008c3e33f83ff
noncomputable def c4479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c4479tl c4479tr
noncomputable def c4479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4479t⟩
theorem c4479tl_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479tl.values = true := by
  decide +kernel
theorem c4479tr_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479tr.values = true := by
  decide +kernel
theorem c4479t_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c4479tl c4479tr (by decide +kernel) c4479tl_closed c4479tr_closed
noncomputable def c4479 : VerifiedNonhalting4 := ⟨c4479M,
  GhostNGram.check_neverHalts c4479M c4479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4479t_closed)⟩
noncomputable def c4480M : Machine 4 := unpackMachine4 16676317477
noncomputable def c4480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3f8c3e33f83fff3f40f133f4c3c00c3c30f0f3c02
noncomputable def c4480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4480t⟩
theorem c4480t_closed : every (GhostNGram.checkLocal c4480M c4480S 1) c4480t.values = true := by
  decide +kernel
noncomputable def c4480 : VerifiedNonhalting4 := ⟨c4480M,
  GhostNGram.check_neverHalts c4480M c4480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4480t_closed)⟩
noncomputable def c4481M : Machine 4 := unpackMachine4 16676477477
noncomputable def c4481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f0f4cfdf3f40f100c3c30f0f0c3d
noncomputable def c4481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0f8cfef3f8cff
noncomputable def c4481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4481tl c4481tr
noncomputable def c4481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4481t⟩
theorem c4481tl_closed : every (GhostNGram.checkLocal c4481M c4481S 1) c4481tl.values = true := by
  decide +kernel
theorem c4481tr_closed : every (GhostNGram.checkLocal c4481M c4481S 1) c4481tr.values = true := by
  decide +kernel
theorem c4481t_closed : every (GhostNGram.checkLocal c4481M c4481S 1) c4481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4481tl c4481tr (by decide +kernel) c4481tl_closed c4481tr_closed
noncomputable def c4481 : VerifiedNonhalting4 := ⟨c4481M,
  GhostNGram.check_neverHalts c4481M c4481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4481t_closed)⟩
noncomputable def c4482M : Machine 4 := unpackMachine4 16676637477
noncomputable def c4482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fbc3e33f83fff008cfdf3f7c3c00c3c3003c4c3e
noncomputable def c4482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4482t⟩
theorem c4482t_closed : every (GhostNGram.checkLocal c4482M c4482S 1) c4482t.values = true := by
  decide +kernel
noncomputable def c4482 : VerifiedNonhalting4 := ⟨c4482M,
  GhostNGram.check_neverHalts c4482M c4482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4482t_closed)⟩
noncomputable def c4483M : Machine 4 := unpackMachine4 16676797477
noncomputable def c4483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30fccfef3fbc3ff008cfdf3f7c3c00c3c3003c4c3e
noncomputable def c4483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4483t⟩
theorem c4483t_closed : every (GhostNGram.checkLocal c4483M c4483S 1) c4483t.values = true := by
  decide +kernel
noncomputable def c4483 : VerifiedNonhalting4 := ⟨c4483M,
  GhostNGram.check_neverHalts c4483M c4483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4483t_closed)⟩
noncomputable def c4484M : Machine 4 := unpackMachine4 16677117477
noncomputable def c4484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe30f8cfe0ffccfdf3f7c3c00c3c3003c7c32
noncomputable def c4484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4484t⟩
theorem c4484t_closed : every (GhostNGram.checkLocal c4484M c4484S 1) c4484t.values = true := by
  decide +kernel
noncomputable def c4484 : VerifiedNonhalting4 := ⟨c4484M,
  GhostNGram.check_neverHalts c4484M c4484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4484t_closed)⟩
noncomputable def c4485M : Machine 4 := unpackMachine4 16677277477
noncomputable def c4485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3f8c3e33f83fff3f40f133f7c3c00c3c30f0c7c32
noncomputable def c4485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4485t⟩
theorem c4485t_closed : every (GhostNGram.checkLocal c4485M c4485S 1) c4485t.values = true := by
  decide +kernel
noncomputable def c4485 : VerifiedNonhalting4 := ⟨c4485M,
  GhostNGram.check_neverHalts c4485M c4485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4485t_closed)⟩
noncomputable def c4486M : Machine 4 := unpackMachine4 16677437477
noncomputable def c4486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe30f8cfe0ffccfdf3f7c3c00c3c3003c7c32
noncomputable def c4486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4486t⟩
theorem c4486t_closed : every (GhostNGram.checkLocal c4486M c4486S 1) c4486t.values = true := by
  decide +kernel
noncomputable def c4486 : VerifiedNonhalting4 := ⟨c4486M,
  GhostNGram.check_neverHalts c4486M c4486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4486t_closed)⟩
noncomputable def c4487M : Machine 4 := unpackMachine4 16677917477
noncomputable def c4487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfe30fbc3ef3fbcfd03c4cfd33f0030f0c3c3cf3f3c32
noncomputable def c4487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4487t⟩
theorem c4487t_closed : every (GhostNGram.checkLocal c4487M c4487S 1) c4487t.values = true := by
  decide +kernel
noncomputable def c4487 : VerifiedNonhalting4 := ⟨c4487M,
  GhostNGram.check_neverHalts c4487M c4487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4487t_closed)⟩
noncomputable def c4488M : Machine 4 := unpackMachine4 16678077477
noncomputable def c4488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe30f8cfe0ffccfdf3f7c3c00c3c3003c7c32
noncomputable def c4488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4488t⟩
theorem c4488t_closed : every (GhostNGram.checkLocal c4488M c4488S 1) c4488t.values = true := by
  decide +kernel
noncomputable def c4488 : VerifiedNonhalting4 := ⟨c4488M,
  GhostNGram.check_neverHalts c4488M c4488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4488t_closed)⟩
noncomputable def c4489M : Machine 4 := unpackMachine4 16678237477
noncomputable def c4489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe30f8cfe0ffccfdf3f7c3c00c3c3003c7c32
noncomputable def c4489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4489t⟩
theorem c4489t_closed : every (GhostNGram.checkLocal c4489M c4489S 1) c4489t.values = true := by
  decide +kernel
noncomputable def c4489 : VerifiedNonhalting4 := ⟨c4489M,
  GhostNGram.check_neverHalts c4489M c4489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4489t_closed)⟩
noncomputable def c4490M : Machine 4 := unpackMachine4 16678397477
noncomputable def c4490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff33fbcfef3fcc3ef3f7c3203c4030f0c3c3c33f7c3e
noncomputable def c4490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4490t⟩
theorem c4490t_closed : every (GhostNGram.checkLocal c4490M c4490S 1) c4490t.values = true := by
  decide +kernel
noncomputable def c4490 : VerifiedNonhalting4 := ⟨c4490M,
  GhostNGram.check_neverHalts c4490M c4490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4490t_closed)⟩
noncomputable def c4491M : Machine 4 := unpackMachine4 16739357497
noncomputable def c4491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4cf1f3c7c3c00c3030f0c00f1
noncomputable def c4491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffcfe30fbc3e33fbc03
noncomputable def c4491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4491tl c4491tr
noncomputable def c4491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4491t⟩
theorem c4491tl_closed : every (GhostNGram.checkLocal c4491M c4491S 1) c4491tl.values = true := by
  decide +kernel
theorem c4491tr_closed : every (GhostNGram.checkLocal c4491M c4491S 1) c4491tr.values = true := by
  decide +kernel
theorem c4491t_closed : every (GhostNGram.checkLocal c4491M c4491S 1) c4491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4491tl c4491tr (by decide +kernel) c4491tl_closed c4491tr_closed
noncomputable def c4491 : VerifiedNonhalting4 := ⟨c4491M,
  GhostNGram.check_neverHalts c4491M c4491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4491t_closed)⟩
noncomputable def c4492M : Machine 4 := unpackMachine4 16931357497
noncomputable def c4492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cfdf3f40f100c3c30f0f30f1
noncomputable def c4492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffc03f3f8003c00c3ff
noncomputable def c4492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4492tl c4492tr
noncomputable def c4492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4492t⟩
theorem c4492tl_closed : every (GhostNGram.checkLocal c4492M c4492S 1) c4492tl.values = true := by
  decide +kernel
theorem c4492tr_closed : every (GhostNGram.checkLocal c4492M c4492S 1) c4492tr.values = true := by
  decide +kernel
theorem c4492t_closed : every (GhostNGram.checkLocal c4492M c4492S 1) c4492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4492tl c4492tr (by decide +kernel) c4492tl_closed c4492tr_closed
noncomputable def c4492 : VerifiedNonhalting4 := ⟨c4492M,
  GhostNGram.check_neverHalts c4492M c4492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4492t_closed)⟩
noncomputable def c4493M : Machine 4 := unpackMachine4 17059357497
noncomputable def c4493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff00ccfef3f83fff3f40f133f4c3c00c3c30f0f0c3e
noncomputable def c4493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4493t⟩
theorem c4493t_closed : every (GhostNGram.checkLocal c4493M c4493S 1) c4493t.values = true := by
  decide +kernel
noncomputable def c4493 : VerifiedNonhalting4 := ⟨c4493M,
  GhostNGram.check_neverHalts c4493M c4493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4493t_closed)⟩
noncomputable def c4494M : Machine 4 := unpackMachine4 17123357497
noncomputable def c4494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef0f4cfdf3f40f100c3c30f0f0c3d
noncomputable def c4494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff33fbcfef00ccff
noncomputable def c4494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4494tl c4494tr
noncomputable def c4494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4494t⟩
theorem c4494tl_closed : every (GhostNGram.checkLocal c4494M c4494S 1) c4494tl.values = true := by
  decide +kernel
theorem c4494tr_closed : every (GhostNGram.checkLocal c4494M c4494S 1) c4494tr.values = true := by
  decide +kernel
theorem c4494t_closed : every (GhostNGram.checkLocal c4494M c4494S 1) c4494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4494tl c4494tr (by decide +kernel) c4494tl_closed c4494tr_closed
noncomputable def c4494 : VerifiedNonhalting4 := ⟨c4494M,
  GhostNGram.check_neverHalts c4494M c4494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4494t_closed)⟩
noncomputable def c4495M : Machine 4 := unpackMachine4 17187357497
noncomputable def c4495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff00ccfef3f83ff30f8cfdf3f7c3c00c3c3003c7c3e
noncomputable def c4495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4495t⟩
theorem c4495t_closed : every (GhostNGram.checkLocal c4495M c4495S 1) c4495t.values = true := by
  decide +kernel
noncomputable def c4495 : VerifiedNonhalting4 := ⟨c4495M,
  GhostNGram.check_neverHalts c4495M c4495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4495t_closed)⟩
noncomputable def c4496M : Machine 4 := unpackMachine4 17379357497
noncomputable def c4496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3333fbcfe0ffccfdf3f7c3c00c3c3003c4c3e
noncomputable def c4496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4496t⟩
theorem c4496t_closed : every (GhostNGram.checkLocal c4496M c4496S 1) c4496t.values = true := by
  decide +kernel
noncomputable def c4496 : VerifiedNonhalting4 := ⟨c4496M,
  GhostNGram.check_neverHalts c4496M c4496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4496t_closed)⟩
noncomputable def c4497M : Machine 4 := unpackMachine4 17571357497
noncomputable def c4497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3333fbcfe0ffccfdf3f7c3c00c3c3003c4c3e
noncomputable def c4497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4497t⟩
theorem c4497t_closed : every (GhostNGram.checkLocal c4497M c4497S 1) c4497t.values = true := by
  decide +kernel
noncomputable def c4497 : VerifiedNonhalting4 := ⟨c4497M,
  GhostNGram.check_neverHalts c4497M c4497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4497t_closed)⟩
noncomputable def c4498M : Machine 4 := unpackMachine4 17763357497
noncomputable def c4498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3333fbcfe0ffccfdf3f7c3c00c3c3003c4c3e
noncomputable def c4498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4498t⟩
theorem c4498t_closed : every (GhostNGram.checkLocal c4498M c4498S 1) c4498t.values = true := by
  decide +kernel
noncomputable def c4498 : VerifiedNonhalting4 := ⟨c4498M,
  GhostNGram.check_neverHalts c4498M c4498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4498t_closed)⟩
noncomputable def c4499M : Machine 4 := unpackMachine4 17827357497
noncomputable def c4499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3333fbcfe0ffccfdf3f7c3c00c3c3003c4c3e
noncomputable def c4499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4499t⟩
theorem c4499t_closed : every (GhostNGram.checkLocal c4499M c4499S 1) c4499t.values = true := by
  decide +kernel
noncomputable def c4499 : VerifiedNonhalting4 := ⟨c4499M,
  GhostNGram.check_neverHalts c4499M c4499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4499t_closed)⟩
noncomputable def c4500M : Machine 4 := unpackMachine4 17891357497
noncomputable def c4500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff3fbc33f3ffc3ef3f4c3e03c4030f0c3c3c33f4cfe
noncomputable def c4500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4500t⟩
theorem c4500t_closed : every (GhostNGram.checkLocal c4500M c4500S 1) c4500t.values = true := by
  decide +kernel
noncomputable def c4500 : VerifiedNonhalting4 := ⟨c4500M,
  GhostNGram.check_neverHalts c4500M c4500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4500t_closed)⟩
noncomputable def c4501M : Machine 4 := unpackMachine4 16675357537
noncomputable def c4501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccfe3ff8cfd03c43f130f8ffcf3f03fcf0f0030f0c03f033f3ffc
noncomputable def c4501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4501t⟩
theorem c4501t_closed : every (GhostNGram.checkLocal c4501M c4501S 1) c4501t.values = true := by
  decide +kernel
noncomputable def c4501 : VerifiedNonhalting4 := ⟨c4501M,
  GhostNGram.check_neverHalts c4501M c4501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4501t_closed)⟩
noncomputable def c4502M : Machine 4 := unpackMachine4 16675357557
noncomputable def c4502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e33f80f100c3c30f0f0cfd
noncomputable def c4502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4502t⟩
theorem c4502t_closed : every (GhostNGram.checkLocal c4502M c4502S 1) c4502t.values = true := by
  decide +kernel
noncomputable def c4502 : VerifiedNonhalting4 := ⟨c4502M,
  GhostNGram.check_neverHalts c4502M c4502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4502t_closed)⟩
noncomputable def c4503M : Machine 4 := unpackMachine4 16675357577
noncomputable def c4503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e33f80f100c3c30f0f0cfd
noncomputable def c4503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4503t⟩
theorem c4503t_closed : every (GhostNGram.checkLocal c4503M c4503S 1) c4503t.values = true := by
  decide +kernel
noncomputable def c4503 : VerifiedNonhalting4 := ⟨c4503M,
  GhostNGram.check_neverHalts c4503M c4503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4503t_closed)⟩
noncomputable def c4504M : Machine 4 := unpackMachine4 16675357597
noncomputable def c4504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fccfef3fbcff30f8cfdf3f7c3c00c3c3003c7c3e
noncomputable def c4504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4504t⟩
theorem c4504t_closed : every (GhostNGram.checkLocal c4504M c4504S 1) c4504t.values = true := by
  decide +kernel
noncomputable def c4504 : VerifiedNonhalting4 := ⟨c4504M,
  GhostNGram.check_neverHalts c4504M c4504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4504t_closed)⟩
noncomputable def c4505M : Machine 4 := unpackMachine4 18019357217
noncomputable def c4505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7cf133f40f100c3030f0c0cf1
noncomputable def c4505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0fbc03f0ffcff
noncomputable def c4505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4505tl c4505tr
noncomputable def c4505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4505t⟩
theorem c4505tl_closed : every (GhostNGram.checkLocal c4505M c4505S 1) c4505tl.values = true := by
  decide +kernel
theorem c4505tr_closed : every (GhostNGram.checkLocal c4505M c4505S 1) c4505tr.values = true := by
  decide +kernel
theorem c4505t_closed : every (GhostNGram.checkLocal c4505M c4505S 1) c4505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4505tl c4505tr (by decide +kernel) c4505tl_closed c4505tr_closed
noncomputable def c4505 : VerifiedNonhalting4 := ⟨c4505M,
  GhostNGram.check_neverHalts c4505M c4505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4505t_closed)⟩
noncomputable def c4506M : Machine 4 := unpackMachine4 18083517217
noncomputable def c4506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4cf1f3c4cfdc0c40f100c3030f0c30f1
noncomputable def c4506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccff30fbc3ef00fcff
noncomputable def c4506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c4506tl c4506tr
noncomputable def c4506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4506t⟩
theorem c4506tl_closed : every (GhostNGram.checkLocal c4506M c4506S 1) c4506tl.values = true := by
  decide +kernel
theorem c4506tr_closed : every (GhostNGram.checkLocal c4506M c4506S 1) c4506tr.values = true := by
  decide +kernel
theorem c4506t_closed : every (GhostNGram.checkLocal c4506M c4506S 1) c4506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c4506tl c4506tr (by decide +kernel) c4506tl_closed c4506tr_closed
noncomputable def c4506 : VerifiedNonhalting4 := ⟨c4506M,
  GhostNGram.check_neverHalts c4506M c4506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4506t_closed)⟩
noncomputable def c4507M : Machine 4 := unpackMachine4 18083677217
noncomputable def c4507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008cfdf3f40f100c3c30c0c70f1
noncomputable def c4507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff00fc3f33fc3ff
noncomputable def c4507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4507tl c4507tr
noncomputable def c4507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4507t⟩
theorem c4507tl_closed : every (GhostNGram.checkLocal c4507M c4507S 1) c4507tl.values = true := by
  decide +kernel
theorem c4507tr_closed : every (GhostNGram.checkLocal c4507M c4507S 1) c4507tr.values = true := by
  decide +kernel
theorem c4507t_closed : every (GhostNGram.checkLocal c4507M c4507S 1) c4507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4507tl c4507tr (by decide +kernel) c4507tl_closed c4507tr_closed
noncomputable def c4507 : VerifiedNonhalting4 := ⟨c4507M,
  GhostNGram.check_neverHalts c4507M c4507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4507t_closed)⟩
noncomputable def c4508M : Machine 4 := unpackMachine4 18083837217
noncomputable def c4508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300233f7cfd00080f100c3c30c0c70f1
noncomputable def c4508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff30fbc03f0ffcff
noncomputable def c4508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c4508tl c4508tr
noncomputable def c4508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4508t⟩
theorem c4508tl_closed : every (GhostNGram.checkLocal c4508M c4508S 1) c4508tl.values = true := by
  decide +kernel
theorem c4508tr_closed : every (GhostNGram.checkLocal c4508M c4508S 1) c4508tr.values = true := by
  decide +kernel
theorem c4508t_closed : every (GhostNGram.checkLocal c4508M c4508S 1) c4508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c4508tl c4508tr (by decide +kernel) c4508tl_closed c4508tr_closed
noncomputable def c4508 : VerifiedNonhalting4 := ⟨c4508M,
  GhostNGram.check_neverHalts c4508M c4508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4508t_closed)⟩
noncomputable def c4509M : Machine 4 := unpackMachine4 18083997217
noncomputable def c4509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c3c4cfdf3f703100c3c3000c40f1
noncomputable def c4509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffc00fc03f0ffcff
noncomputable def c4509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4509tl c4509tr
noncomputable def c4509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4509t⟩
theorem c4509tl_closed : every (GhostNGram.checkLocal c4509M c4509S 1) c4509tl.values = true := by
  decide +kernel
theorem c4509tr_closed : every (GhostNGram.checkLocal c4509M c4509S 1) c4509tr.values = true := by
  decide +kernel
theorem c4509t_closed : every (GhostNGram.checkLocal c4509M c4509S 1) c4509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4509tl c4509tr (by decide +kernel) c4509tl_closed c4509tr_closed
noncomputable def c4509 : VerifiedNonhalting4 := ⟨c4509M,
  GhostNGram.check_neverHalts c4509M c4509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4509t_closed)⟩
noncomputable def c4510M : Machine 4 := unpackMachine4 18084477217
noncomputable def c4510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0230fb03d33f7cfd03c70f100c3c30c0c403d
noncomputable def c4510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3fff30fc3f030f0c3330ccff
noncomputable def c4510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c4510tl c4510tr
noncomputable def c4510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4510t⟩
theorem c4510tl_closed : every (GhostNGram.checkLocal c4510M c4510S 1) c4510tl.values = true := by
  decide +kernel
theorem c4510tr_closed : every (GhostNGram.checkLocal c4510M c4510S 1) c4510tr.values = true := by
  decide +kernel
theorem c4510t_closed : every (GhostNGram.checkLocal c4510M c4510S 1) c4510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c4510tl c4510tr (by decide +kernel) c4510tl_closed c4510tr_closed
noncomputable def c4510 : VerifiedNonhalting4 := ⟨c4510M,
  GhostNGram.check_neverHalts c4510M c4510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4510t_closed)⟩
noncomputable def c4511M : Machine 4 := unpackMachine4 18084637217
noncomputable def c4511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ec0fbcfdc3f4cfd30080f1c3c7c3000c0c30c0c40fd
noncomputable def c4511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffffc3f0ff3c3f00c3c33f0ccff
noncomputable def c4511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4511tl c4511tr
noncomputable def c4511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4511t⟩
theorem c4511tl_closed : every (GhostNGram.checkLocal c4511M c4511S 1) c4511tl.values = true := by
  decide +kernel
theorem c4511tr_closed : every (GhostNGram.checkLocal c4511M c4511S 1) c4511tr.values = true := by
  decide +kernel
theorem c4511t_closed : every (GhostNGram.checkLocal c4511M c4511S 1) c4511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4511tl c4511tr (by decide +kernel) c4511tl_closed c4511tr_closed
noncomputable def c4511 : VerifiedNonhalting4 := ⟨c4511M,
  GhostNGram.check_neverHalts c4511M c4511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4511t_closed)⟩
noncomputable def c4512M : Machine 4 := unpackMachine4 18084797217
noncomputable def c4512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300fcfd3008c3e03c70f100c3c30c0c4cfd
noncomputable def c4512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff00ff03ff0ffcff
noncomputable def c4512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c4512tl c4512tr
noncomputable def c4512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4512t⟩
theorem c4512tl_closed : every (GhostNGram.checkLocal c4512M c4512S 1) c4512tl.values = true := by
  decide +kernel
theorem c4512tr_closed : every (GhostNGram.checkLocal c4512M c4512S 1) c4512tr.values = true := by
  decide +kernel
theorem c4512t_closed : every (GhostNGram.checkLocal c4512M c4512S 1) c4512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c4512tl c4512tr (by decide +kernel) c4512tl_closed c4512tr_closed
noncomputable def c4512 : VerifiedNonhalting4 := ⟨c4512M,
  GhostNGram.check_neverHalts c4512M c4512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4512t_closed)⟩
noncomputable def c4513M : Machine 4 := unpackMachine4 18085117217
noncomputable def c4513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f40f100c3c30c0c70f1
noncomputable def c4513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff00fc3f33fc3ff
noncomputable def c4513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4513tl c4513tr
noncomputable def c4513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4513t⟩
theorem c4513tl_closed : every (GhostNGram.checkLocal c4513M c4513S 1) c4513tl.values = true := by
  decide +kernel
theorem c4513tr_closed : every (GhostNGram.checkLocal c4513M c4513S 1) c4513tr.values = true := by
  decide +kernel
theorem c4513t_closed : every (GhostNGram.checkLocal c4513M c4513S 1) c4513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4513tl c4513tr (by decide +kernel) c4513tl_closed c4513tr_closed
noncomputable def c4513 : VerifiedNonhalting4 := ⟨c4513M,
  GhostNGram.check_neverHalts c4513M c4513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4513t_closed)⟩
noncomputable def c4514M : Machine 4 := unpackMachine4 18085277217
noncomputable def c4514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f7c3100c3c30c0c40f1
noncomputable def c4514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff30fbc03f0ffcff
noncomputable def c4514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4514tl c4514tr
noncomputable def c4514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4514t⟩
theorem c4514tl_closed : every (GhostNGram.checkLocal c4514M c4514S 1) c4514tl.values = true := by
  decide +kernel
theorem c4514tr_closed : every (GhostNGram.checkLocal c4514M c4514S 1) c4514tr.values = true := by
  decide +kernel
theorem c4514t_closed : every (GhostNGram.checkLocal c4514M c4514S 1) c4514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4514tl c4514tr (by decide +kernel) c4514tl_closed c4514tr_closed
noncomputable def c4514 : VerifiedNonhalting4 := ⟨c4514M,
  GhostNGram.check_neverHalts c4514M c4514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4514t_closed)⟩
noncomputable def c4515M : Machine 4 := unpackMachine4 18085437217
noncomputable def c4515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30c80f100c3c30c0c70f1
noncomputable def c4515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff00fc3f33fc3ff
noncomputable def c4515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4515tl c4515tr
noncomputable def c4515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4515t⟩
theorem c4515tl_closed : every (GhostNGram.checkLocal c4515M c4515S 1) c4515tl.values = true := by
  decide +kernel
theorem c4515tr_closed : every (GhostNGram.checkLocal c4515M c4515S 1) c4515tr.values = true := by
  decide +kernel
theorem c4515t_closed : every (GhostNGram.checkLocal c4515M c4515S 1) c4515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4515tl c4515tr (by decide +kernel) c4515tl_closed c4515tr_closed
noncomputable def c4515 : VerifiedNonhalting4 := ⟨c4515M,
  GhostNGram.check_neverHalts c4515M c4515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4515t_closed)⟩
noncomputable def c4516M : Machine 4 := unpackMachine4 18085597217
noncomputable def c4516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f40f100c3c30c0c70f1
noncomputable def c4516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff00fc3f33fc3ff
noncomputable def c4516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4516tl c4516tr
noncomputable def c4516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4516t⟩
theorem c4516tl_closed : every (GhostNGram.checkLocal c4516M c4516S 1) c4516tl.values = true := by
  decide +kernel
theorem c4516tr_closed : every (GhostNGram.checkLocal c4516M c4516S 1) c4516tr.values = true := by
  decide +kernel
theorem c4516t_closed : every (GhostNGram.checkLocal c4516M c4516S 1) c4516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4516tl c4516tr (by decide +kernel) c4516tl_closed c4516tr_closed
noncomputable def c4516 : VerifiedNonhalting4 := ⟨c4516M,
  GhostNGram.check_neverHalts c4516M c4516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4516t_closed)⟩
noncomputable def c4517M : Machine 4 := unpackMachine4 18086077217
noncomputable def c4517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3230fb0fd33f7cfd03c70f100c3c30c0c40fd
noncomputable def c4517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffff0fc3f0f0f3c33f0ccff
noncomputable def c4517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c4517tl c4517tr
noncomputable def c4517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4517t⟩
theorem c4517tl_closed : every (GhostNGram.checkLocal c4517M c4517S 1) c4517tl.values = true := by
  decide +kernel
theorem c4517tr_closed : every (GhostNGram.checkLocal c4517M c4517S 1) c4517tr.values = true := by
  decide +kernel
theorem c4517t_closed : every (GhostNGram.checkLocal c4517M c4517S 1) c4517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c4517tl c4517tr (by decide +kernel) c4517tl_closed c4517tr_closed
noncomputable def c4517 : VerifiedNonhalting4 := ⟨c4517M,
  GhostNGram.check_neverHalts c4517M c4517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4517t_closed)⟩
noncomputable def c4518M : Machine 4 := unpackMachine4 18086397217
noncomputable def c4518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fcfd30c8c3e03c70f100c3c30c0c4cfd
noncomputable def c4518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c4518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c4518tl c4518tr
noncomputable def c4518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4518t⟩
theorem c4518tl_closed : every (GhostNGram.checkLocal c4518M c4518S 1) c4518tl.values = true := by
  decide +kernel
theorem c4518tr_closed : every (GhostNGram.checkLocal c4518M c4518S 1) c4518tr.values = true := by
  decide +kernel
theorem c4518t_closed : every (GhostNGram.checkLocal c4518M c4518S 1) c4518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c4518tl c4518tr (by decide +kernel) c4518tl_closed c4518tr_closed
noncomputable def c4518 : VerifiedNonhalting4 := ⟨c4518M,
  GhostNGram.check_neverHalts c4518M c4518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4518t_closed)⟩
noncomputable def c4519M : Machine 4 := unpackMachine4 18147517217
noncomputable def c4519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcfff0fccff0ffcc3ef3f7002c3c4030f0c00f133f7c03
noncomputable def c4519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4519t⟩
theorem c4519t_closed : every (GhostNGram.checkLocal c4519M c4519S 1) c4519t.values = true := by
  decide +kernel
noncomputable def c4519 : VerifiedNonhalting4 := ⟨c4519M,
  GhostNGram.check_neverHalts c4519M c4519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4519t_closed)⟩
noncomputable def c4520M : Machine 4 := unpackMachine4 18147677217
noncomputable def c4520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c4cfdf3f703100c3c3000c40f1
noncomputable def c4520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff30fbc03f0ffcff
noncomputable def c4520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c4520tl c4520tr
noncomputable def c4520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4520t⟩
theorem c4520tl_closed : every (GhostNGram.checkLocal c4520M c4520S 1) c4520tl.values = true := by
  decide +kernel
theorem c4520tr_closed : every (GhostNGram.checkLocal c4520M c4520S 1) c4520tr.values = true := by
  decide +kernel
theorem c4520t_closed : every (GhostNGram.checkLocal c4520M c4520S 1) c4520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c4520tl c4520tr (by decide +kernel) c4520tl_closed c4520tr_closed
noncomputable def c4520 : VerifiedNonhalting4 := ⟨c4520M,
  GhostNGram.check_neverHalts c4520M c4520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4520t_closed)⟩
noncomputable def c4521M : Machine 4 := unpackMachine4 18147837217
noncomputable def c4521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00bcfd000b0f100c3c3003c4cfd
noncomputable def c4521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff00fc3f33fc3ff
noncomputable def c4521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4521tl c4521tr
noncomputable def c4521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4521t⟩
theorem c4521tl_closed : every (GhostNGram.checkLocal c4521M c4521S 1) c4521tl.values = true := by
  decide +kernel
theorem c4521tr_closed : every (GhostNGram.checkLocal c4521M c4521S 1) c4521tr.values = true := by
  decide +kernel
theorem c4521t_closed : every (GhostNGram.checkLocal c4521M c4521S 1) c4521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4521tl c4521tr (by decide +kernel) c4521tl_closed c4521tr_closed
noncomputable def c4521 : VerifiedNonhalting4 := ⟨c4521M,
  GhostNGram.check_neverHalts c4521M c4521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4521t_closed)⟩
noncomputable def c4522M : Machine 4 := unpackMachine4 18147997217
noncomputable def c4522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3f4002c00b0f100c3c3003c4cfd
noncomputable def c4522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff00fc3f33fc3ff
noncomputable def c4522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c4522tl c4522tr
noncomputable def c4522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4522t⟩
theorem c4522tl_closed : every (GhostNGram.checkLocal c4522M c4522S 1) c4522tl.values = true := by
  decide +kernel
theorem c4522tr_closed : every (GhostNGram.checkLocal c4522M c4522S 1) c4522tr.values = true := by
  decide +kernel
theorem c4522t_closed : every (GhostNGram.checkLocal c4522M c4522S 1) c4522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c4522tl c4522tr (by decide +kernel) c4522tl_closed c4522tr_closed
noncomputable def c4522 : VerifiedNonhalting4 := ⟨c4522M,
  GhostNGram.check_neverHalts c4522M c4522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4522t_closed)⟩
noncomputable def c4523M : Machine 4 := unpackMachine4 18148317217
noncomputable def c4523tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e3c3f7f0fdf000800f1000c0f030fc0c030fd
noncomputable def c4523tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ff00ffc33ff3cffcf0ff3c0fff03f0c3fff0ff
noncomputable def c4523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c4523tl c4523tr
noncomputable def c4523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c4523t⟩
theorem c4523tl_closed : every (GhostNGram.checkLocal c4523M c4523S 2) c4523tl.values = true := by
  decide +kernel
theorem c4523tr_closed : every (GhostNGram.checkLocal c4523M c4523S 2) c4523tr.values = true := by
  decide +kernel
theorem c4523t_closed : every (GhostNGram.checkLocal c4523M c4523S 2) c4523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c4523tl c4523tr (by decide +kernel) c4523tl_closed c4523tr_closed
noncomputable def c4523 : VerifiedNonhalting4 := ⟨c4523M,
  GhostNGram.check_neverHalts c4523M c4523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4523t_closed)⟩
noncomputable def c4524M : Machine 4 := unpackMachine4 18148477217
noncomputable def c4524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00bc3d33f7cfdf0c40f100c3c3030c4c3d
noncomputable def c4524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff30fbc0330fccff
noncomputable def c4524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c4524tl c4524tr
noncomputable def c4524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4524t⟩
theorem c4524tl_closed : every (GhostNGram.checkLocal c4524M c4524S 1) c4524tl.values = true := by
  decide +kernel
theorem c4524tr_closed : every (GhostNGram.checkLocal c4524M c4524S 1) c4524tr.values = true := by
  decide +kernel
theorem c4524t_closed : every (GhostNGram.checkLocal c4524M c4524S 1) c4524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c4524tl c4524tr (by decide +kernel) c4524tl_closed c4524tr_closed
noncomputable def c4524 : VerifiedNonhalting4 := ⟨c4524M,
  GhostNGram.check_neverHalts c4524M c4524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4524t_closed)⟩
noncomputable def c4525M : Machine 4 := unpackMachine4 18148637217
noncomputable def c4525tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0020c0fbf0fdf0008f002003c430fd000c0f030fc0c0f0fd
noncomputable def c4525tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffff0ff00ffc33fffc0fc30fffc0fbf0033c0fcf0ff
noncomputable def c4525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c4525tl c4525tr
noncomputable def c4525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c4525t⟩
theorem c4525tl_closed : every (GhostNGram.checkLocal c4525M c4525S 2) c4525tl.values = true := by
  decide +kernel
theorem c4525tr_closed : every (GhostNGram.checkLocal c4525M c4525S 2) c4525tr.values = true := by
  decide +kernel
theorem c4525t_closed : every (GhostNGram.checkLocal c4525M c4525S 2) c4525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c4525tl c4525tr (by decide +kernel) c4525tl_closed c4525tr_closed
noncomputable def c4525 : VerifiedNonhalting4 := ⟨c4525M,
  GhostNGram.check_neverHalts c4525M c4525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4525t_closed)⟩
noncomputable def c4526M : Machine 4 := unpackMachine4 18148797217
noncomputable def c4526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc03f0ffcff30fbcfdc0080f100c3c3033f4c03
noncomputable def c4526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4526t⟩
theorem c4526t_closed : every (GhostNGram.checkLocal c4526M c4526S 1) c4526t.values = true := by
  decide +kernel
noncomputable def c4526 : VerifiedNonhalting4 := ⟨c4526M,
  GhostNGram.check_neverHalts c4526M c4526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4526t_closed)⟩
noncomputable def c4527M : Machine 4 := unpackMachine4 18149277217
noncomputable def c4527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c4cfdf3f7c3100c3c3030c40f1
noncomputable def c4527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff30fbc03f0ffcff
noncomputable def c4527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4527tl c4527tr
noncomputable def c4527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4527t⟩
theorem c4527tl_closed : every (GhostNGram.checkLocal c4527M c4527S 1) c4527tl.values = true := by
  decide +kernel
theorem c4527tr_closed : every (GhostNGram.checkLocal c4527M c4527S 1) c4527tr.values = true := by
  decide +kernel
theorem c4527t_closed : every (GhostNGram.checkLocal c4527M c4527S 1) c4527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4527tl c4527tr (by decide +kernel) c4527tl_closed c4527tr_closed
noncomputable def c4527 : VerifiedNonhalting4 := ⟨c4527M,
  GhostNGram.check_neverHalts c4527M c4527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4527t_closed)⟩
noncomputable def c4528M : Machine 4 := unpackMachine4 18149437217
noncomputable def c4528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3f703230cb0f100c3c3003c4cfd
noncomputable def c4528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff00fc3f33fc3ff
noncomputable def c4528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4528tl c4528tr
noncomputable def c4528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4528t⟩
theorem c4528tl_closed : every (GhostNGram.checkLocal c4528M c4528S 1) c4528tl.values = true := by
  decide +kernel
theorem c4528tr_closed : every (GhostNGram.checkLocal c4528M c4528S 1) c4528tr.values = true := by
  decide +kernel
theorem c4528t_closed : every (GhostNGram.checkLocal c4528M c4528S 1) c4528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4528tl c4528tr (by decide +kernel) c4528tl_closed c4528tr_closed
noncomputable def c4528 : VerifiedNonhalting4 := ⟨c4528M,
  GhostNGram.check_neverHalts c4528M c4528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4528t_closed)⟩
noncomputable def c4529M : Machine 4 := unpackMachine4 18149597217
noncomputable def c4529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcfdc0cb0f100c3c3003c4cfd
noncomputable def c4529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff00fc3f33fc3ff
noncomputable def c4529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c4529tl c4529tr
noncomputable def c4529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4529t⟩
theorem c4529tl_closed : every (GhostNGram.checkLocal c4529M c4529S 1) c4529tl.values = true := by
  decide +kernel
theorem c4529tr_closed : every (GhostNGram.checkLocal c4529M c4529S 1) c4529tr.values = true := by
  decide +kernel
theorem c4529t_closed : every (GhostNGram.checkLocal c4529M c4529S 1) c4529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c4529tl c4529tr (by decide +kernel) c4529tl_closed c4529tr_closed
noncomputable def c4529 : VerifiedNonhalting4 := ⟨c4529M,
  GhostNGram.check_neverHalts c4529M c4529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4529t_closed)⟩
noncomputable def c4530M : Machine 4 := unpackMachine4 18149917217
noncomputable def c4530tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fbf0033cff7f3fdf00c800f10c3f4f0f0000c0f030fc3c033fd
noncomputable def c4530tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffc03ff0cffcf0fffc0fc30fffc3fcf3ff
noncomputable def c4530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c4530tl c4530tr
noncomputable def c4530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4530t⟩
theorem c4530tl_closed : every (GhostNGram.checkLocal c4530M c4530S 2) c4530tl.values = true := by
  decide +kernel
theorem c4530tr_closed : every (GhostNGram.checkLocal c4530M c4530S 2) c4530tr.values = true := by
  decide +kernel
theorem c4530t_closed : every (GhostNGram.checkLocal c4530M c4530S 2) c4530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c4530tl c4530tr (by decide +kernel) c4530tl_closed c4530tr_closed
noncomputable def c4530 : VerifiedNonhalting4 := ⟨c4530M,
  GhostNGram.check_neverHalts c4530M c4530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4530t_closed)⟩
noncomputable def c4531M : Machine 4 := unpackMachine4 18150077217
noncomputable def c4531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfdf3f4cf100c3c3003c7cf1
noncomputable def c4531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0fbc03f0ffcff
noncomputable def c4531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4531tl c4531tr
noncomputable def c4531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4531t⟩
theorem c4531tl_closed : every (GhostNGram.checkLocal c4531M c4531S 1) c4531tl.values = true := by
  decide +kernel
theorem c4531tr_closed : every (GhostNGram.checkLocal c4531M c4531S 1) c4531tr.values = true := by
  decide +kernel
theorem c4531t_closed : every (GhostNGram.checkLocal c4531M c4531S 1) c4531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4531tl c4531tr (by decide +kernel) c4531tl_closed c4531tr_closed
noncomputable def c4531 : VerifiedNonhalting4 := ⟨c4531M,
  GhostNGram.check_neverHalts c4531M c4531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4531t_closed)⟩
noncomputable def c4532M : Machine 4 := unpackMachine4 18339357357
noncomputable def c4532tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf033ff03033f3000c3c300cc3cf0
noncomputable def c4532tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f4c3dfc300f100f7c3d
noncomputable def c4532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c4532tll c4532tlr
noncomputable def c4532trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffcc3ff0ff0330f8f3ef00c0c3
noncomputable def c4532trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c4532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c4532trl c4532trr
noncomputable def c4532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4532tl c4532tr
noncomputable def c4532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4532t⟩
theorem c4532tll_closed : every (GhostNGram.checkLocal c4532M c4532S 1) c4532tll.values = true := by
  decide +kernel
theorem c4532tlr_closed : every (GhostNGram.checkLocal c4532M c4532S 1) c4532tlr.values = true := by
  decide +kernel
theorem c4532tl_closed : every (GhostNGram.checkLocal c4532M c4532S 1) c4532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c4532tll c4532tlr (by decide +kernel) c4532tll_closed c4532tlr_closed
theorem c4532trl_closed : every (GhostNGram.checkLocal c4532M c4532S 1) c4532trl.values = true := by
  decide +kernel
theorem c4532trr_closed : every (GhostNGram.checkLocal c4532M c4532S 1) c4532trr.values = true := by
  decide +kernel
theorem c4532tr_closed : every (GhostNGram.checkLocal c4532M c4532S 1) c4532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c4532trl c4532trr (by decide +kernel) c4532trl_closed c4532trr_closed
theorem c4532t_closed : every (GhostNGram.checkLocal c4532M c4532S 1) c4532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4532tl c4532tr (by decide +kernel) c4532tl_closed c4532tr_closed
noncomputable def c4532 : VerifiedNonhalting4 := ⟨c4532M,
  GhostNGram.check_neverHalts c4532M c4532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4532t_closed)⟩
noncomputable def c4533M : Machine 4 := unpackMachine4 18339357377
noncomputable def c4533tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f30f3c033000c0c30f0c0f30
noncomputable def c4533tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f40f1f030f0cfc300fd
noncomputable def c4533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c4533tll c4533tlr
noncomputable def c4533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fff3ff3fc3c3fc0fcc33cf803e30fbc3ef00ffc3
noncomputable def c4533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4533tl c4533tr
noncomputable def c4533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4533t⟩
theorem c4533tll_closed : every (GhostNGram.checkLocal c4533M c4533S 1) c4533tll.values = true := by
  decide +kernel
theorem c4533tlr_closed : every (GhostNGram.checkLocal c4533M c4533S 1) c4533tlr.values = true := by
  decide +kernel
theorem c4533tl_closed : every (GhostNGram.checkLocal c4533M c4533S 1) c4533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c4533tll c4533tlr (by decide +kernel) c4533tll_closed c4533tlr_closed
theorem c4533tr_closed : every (GhostNGram.checkLocal c4533M c4533S 1) c4533tr.values = true := by
  decide +kernel
theorem c4533t_closed : every (GhostNGram.checkLocal c4533M c4533S 1) c4533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4533tl c4533tr (by decide +kernel) c4533tl_closed c4533tr_closed
noncomputable def c4533 : VerifiedNonhalting4 := ⟨c4533M,
  GhostNGram.check_neverHalts c4533M c4533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4533t_closed)⟩
noncomputable def c4534M : Machine 4 := unpackMachine4 18339357577
noncomputable def c4534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe33f7cfd30fbc3c00c3c3030f00f1
noncomputable def c4534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc03f0ffcff
noncomputable def c4534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4534tl c4534tr
noncomputable def c4534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4534t⟩
theorem c4534tl_closed : every (GhostNGram.checkLocal c4534M c4534S 1) c4534tl.values = true := by
  decide +kernel
theorem c4534tr_closed : every (GhostNGram.checkLocal c4534M c4534S 1) c4534tr.values = true := by
  decide +kernel
theorem c4534t_closed : every (GhostNGram.checkLocal c4534M c4534S 1) c4534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4534tl c4534tr (by decide +kernel) c4534tl_closed c4534tr_closed
noncomputable def c4534 : VerifiedNonhalting4 := ⟨c4534M,
  GhostNGram.check_neverHalts c4534M c4534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4534t_closed)⟩
noncomputable def c4535M : Machine 4 := unpackMachine4 18403357217
noncomputable def c4535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cfdf3f4c3d00c3c3003c7c3d
noncomputable def c4535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c4535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c4535tl c4535tr
noncomputable def c4535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4535t⟩
theorem c4535tl_closed : every (GhostNGram.checkLocal c4535M c4535S 1) c4535tl.values = true := by
  decide +kernel
theorem c4535tr_closed : every (GhostNGram.checkLocal c4535M c4535S 1) c4535tr.values = true := by
  decide +kernel
theorem c4535t_closed : every (GhostNGram.checkLocal c4535M c4535S 1) c4535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c4535tl c4535tr (by decide +kernel) c4535tl_closed c4535tr_closed
noncomputable def c4535 : VerifiedNonhalting4 := ⟨c4535M,
  GhostNGram.check_neverHalts c4535M c4535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4535t_closed)⟩
noncomputable def c4536M : Machine 4 := unpackMachine4 18467357217
noncomputable def c4536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0fbcfd30f80f100c3c3033f7c03
noncomputable def c4536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4536t⟩
theorem c4536t_closed : every (GhostNGram.checkLocal c4536M c4536S 1) c4536t.values = true := by
  decide +kernel
noncomputable def c4536 : VerifiedNonhalting4 := ⟨c4536M,
  GhostNGram.check_neverHalts c4536M c4536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4536t_closed)⟩
noncomputable def c4537M : Machine 4 := unpackMachine4 18659357217
noncomputable def c4537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcfd30f80f100c3c3033f7c33
noncomputable def c4537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4537t⟩
theorem c4537t_closed : every (GhostNGram.checkLocal c4537M c4537S 1) c4537t.values = true := by
  decide +kernel
noncomputable def c4537 : VerifiedNonhalting4 := ⟨c4537M,
  GhostNGram.check_neverHalts c4537M c4537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4537t_closed)⟩
noncomputable def c4538M : Machine 4 := unpackMachine4 18723517217
noncomputable def c4538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd33c7cf133f7c3100c3030f0c00f1
noncomputable def c4538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f30fbc3ef0cccff
noncomputable def c4538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c4538tl c4538tr
noncomputable def c4538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4538t⟩
theorem c4538tl_closed : every (GhostNGram.checkLocal c4538M c4538S 1) c4538tl.values = true := by
  decide +kernel
theorem c4538tr_closed : every (GhostNGram.checkLocal c4538M c4538S 1) c4538tr.values = true := by
  decide +kernel
theorem c4538t_closed : every (GhostNGram.checkLocal c4538M c4538S 1) c4538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c4538tl c4538tr (by decide +kernel) c4538tl_closed c4538tr_closed
noncomputable def c4538 : VerifiedNonhalting4 := ⟨c4538M,
  GhostNGram.check_neverHalts c4538M c4538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4538t_closed)⟩
noncomputable def c4539M : Machine 4 := unpackMachine4 18723677217
noncomputable def c4539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c3c4cfdf3f7c3100c3c30c0c40f1
noncomputable def c4539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff30fbc33f0ffcff
noncomputable def c4539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c4539tl c4539tr
noncomputable def c4539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4539t⟩
theorem c4539tl_closed : every (GhostNGram.checkLocal c4539M c4539S 1) c4539tl.values = true := by
  decide +kernel
theorem c4539tr_closed : every (GhostNGram.checkLocal c4539M c4539S 1) c4539tr.values = true := by
  decide +kernel
theorem c4539t_closed : every (GhostNGram.checkLocal c4539M c4539S 1) c4539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c4539tl c4539tr (by decide +kernel) c4539tl_closed c4539tr_closed
noncomputable def c4539 : VerifiedNonhalting4 := ⟨c4539M,
  GhostNGram.check_neverHalts c4539M c4539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4539t_closed)⟩
noncomputable def c4540M : Machine 4 := unpackMachine4 18723837217
noncomputable def c4540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300233f7cfd00080f100c3c30f0c70f1
noncomputable def c4540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff30fbc33f0ffcff
noncomputable def c4540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c4540tl c4540tr
noncomputable def c4540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4540t⟩
theorem c4540tl_closed : every (GhostNGram.checkLocal c4540M c4540S 1) c4540tl.values = true := by
  decide +kernel
theorem c4540tr_closed : every (GhostNGram.checkLocal c4540M c4540S 1) c4540tr.values = true := by
  decide +kernel
theorem c4540t_closed : every (GhostNGram.checkLocal c4540M c4540S 1) c4540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c4540tl c4540tr (by decide +kernel) c4540tl_closed c4540tr_closed
noncomputable def c4540 : VerifiedNonhalting4 := ⟨c4540M,
  GhostNGram.check_neverHalts c4540M c4540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4540t_closed)⟩
noncomputable def c4541M : Machine 4 := unpackMachine4 18723997217
noncomputable def c4541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3c4cfdf3f7c3100c3c3030c40f1
noncomputable def c4541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffc0cfc33f0ffcff
noncomputable def c4541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4541tl c4541tr
noncomputable def c4541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4541t⟩
theorem c4541tl_closed : every (GhostNGram.checkLocal c4541M c4541S 1) c4541tl.values = true := by
  decide +kernel
theorem c4541tr_closed : every (GhostNGram.checkLocal c4541M c4541S 1) c4541tr.values = true := by
  decide +kernel
theorem c4541t_closed : every (GhostNGram.checkLocal c4541M c4541S 1) c4541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4541tl c4541tr (by decide +kernel) c4541tl_closed c4541tr_closed
noncomputable def c4541 : VerifiedNonhalting4 := ⟨c4541M,
  GhostNGram.check_neverHalts c4541M c4541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4541t_closed)⟩
noncomputable def c4542M : Machine 4 := unpackMachine4 18724477217
noncomputable def c4542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f0f4cfdf3f40f100c3c30f0c4c3d
noncomputable def c4542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c4542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4542tl c4542tr
noncomputable def c4542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4542t⟩
theorem c4542tl_closed : every (GhostNGram.checkLocal c4542M c4542S 1) c4542tl.values = true := by
  decide +kernel
theorem c4542tr_closed : every (GhostNGram.checkLocal c4542M c4542S 1) c4542tr.values = true := by
  decide +kernel
theorem c4542t_closed : every (GhostNGram.checkLocal c4542M c4542S 1) c4542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4542tl c4542tr (by decide +kernel) c4542tl_closed c4542tr_closed
noncomputable def c4542 : VerifiedNonhalting4 := ⟨c4542M,
  GhostNGram.check_neverHalts c4542M c4542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4542t_closed)⟩
noncomputable def c4543M : Machine 4 := unpackMachine4 18724637217
noncomputable def c4543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fcc3ef3f7c0203c4030f0c3c3133f7c3e
noncomputable def c4543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4543t⟩
theorem c4543t_closed : every (GhostNGram.checkLocal c4543M c4543S 1) c4543t.values = true := by
  decide +kernel
noncomputable def c4543 : VerifiedNonhalting4 := ⟨c4543M,
  GhostNGram.check_neverHalts c4543M c4543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4543t_closed)⟩
noncomputable def c4544M : Machine 4 := unpackMachine4 18724797217
noncomputable def c4544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff30ffc3ff3fcc3ef3f7c0203c4030f0c3c3133f7c33
noncomputable def c4544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4544t⟩
theorem c4544t_closed : every (GhostNGram.checkLocal c4544M c4544S 1) c4544t.values = true := by
  decide +kernel
noncomputable def c4544 : VerifiedNonhalting4 := ⟨c4544M,
  GhostNGram.check_neverHalts c4544M c4544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4544t_closed)⟩
noncomputable def c4545M : Machine 4 := unpackMachine4 18725117217
noncomputable def c4545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c4545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4545t⟩
theorem c4545t_closed : every (GhostNGram.checkLocal c4545M c4545S 1) c4545t.values = true := by
  decide +kernel
noncomputable def c4545 : VerifiedNonhalting4 := ⟨c4545M,
  GhostNGram.check_neverHalts c4545M c4545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4545t_closed)⟩
noncomputable def c4546M : Machine 4 := unpackMachine4 18725277217
noncomputable def c4546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c4546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4546t⟩
theorem c4546t_closed : every (GhostNGram.checkLocal c4546M c4546S 1) c4546t.values = true := by
  decide +kernel
noncomputable def c4546 : VerifiedNonhalting4 := ⟨c4546M,
  GhostNGram.check_neverHalts c4546M c4546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4546t_closed)⟩
noncomputable def c4547M : Machine 4 := unpackMachine4 18725437217
noncomputable def c4547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c4547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4547t⟩
theorem c4547t_closed : every (GhostNGram.checkLocal c4547M c4547S 1) c4547t.values = true := by
  decide +kernel
noncomputable def c4547 : VerifiedNonhalting4 := ⟨c4547M,
  GhostNGram.check_neverHalts c4547M c4547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4547t_closed)⟩
noncomputable def c4548M : Machine 4 := unpackMachine4 18725597217
noncomputable def c4548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c4548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4548t⟩
theorem c4548t_closed : every (GhostNGram.checkLocal c4548M c4548S 1) c4548t.values = true := by
  decide +kernel
noncomputable def c4548 : VerifiedNonhalting4 := ⟨c4548M,
  GhostNGram.check_neverHalts c4548M c4548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4548t_closed)⟩
noncomputable def c4549M : Machine 4 := unpackMachine4 18726077217
noncomputable def c4549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c4549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4549t⟩
theorem c4549t_closed : every (GhostNGram.checkLocal c4549M c4549S 1) c4549t.values = true := by
  decide +kernel
noncomputable def c4549 : VerifiedNonhalting4 := ⟨c4549M,
  GhostNGram.check_neverHalts c4549M c4549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4549t_closed)⟩
noncomputable def c4550M : Machine 4 := unpackMachine4 18726397217
noncomputable def c4550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c4550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4550t⟩
theorem c4550t_closed : every (GhostNGram.checkLocal c4550M c4550S 1) c4550t.values = true := by
  decide +kernel
noncomputable def c4550 : VerifiedNonhalting4 := ⟨c4550M,
  GhostNGram.check_neverHalts c4550M c4550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4550t_closed)⟩
noncomputable def c4551M : Machine 4 := unpackMachine4 18787517217
noncomputable def c4551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f3c4cfdf3f40f100c3030f0c0cf1
noncomputable def c4551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0fbc33f0ffcff
noncomputable def c4551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4551tl c4551tr
noncomputable def c4551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4551t⟩
theorem c4551tl_closed : every (GhostNGram.checkLocal c4551M c4551S 1) c4551tl.values = true := by
  decide +kernel
theorem c4551tr_closed : every (GhostNGram.checkLocal c4551M c4551S 1) c4551tr.values = true := by
  decide +kernel
theorem c4551t_closed : every (GhostNGram.checkLocal c4551M c4551S 1) c4551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4551tl c4551tr (by decide +kernel) c4551tl_closed c4551tr_closed
noncomputable def c4551 : VerifiedNonhalting4 := ⟨c4551M,
  GhostNGram.check_neverHalts c4551M c4551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4551t_closed)⟩
noncomputable def c4552M : Machine 4 := unpackMachine4 18787677217
noncomputable def c4552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0233f7cfd30080f100c3c30c0c70f1
noncomputable def c4552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff0cfc3f33fc3ff
noncomputable def c4552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4552tl c4552tr
noncomputable def c4552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4552t⟩
theorem c4552tl_closed : every (GhostNGram.checkLocal c4552M c4552S 1) c4552tl.values = true := by
  decide +kernel
theorem c4552tr_closed : every (GhostNGram.checkLocal c4552M c4552S 1) c4552tr.values = true := by
  decide +kernel
theorem c4552t_closed : every (GhostNGram.checkLocal c4552M c4552S 1) c4552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4552tl c4552tr (by decide +kernel) c4552tl_closed c4552tr_closed
noncomputable def c4552 : VerifiedNonhalting4 := ⟨c4552M,
  GhostNGram.check_neverHalts c4552M c4552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4552t_closed)⟩
noncomputable def c4553M : Machine 4 := unpackMachine4 18787837217
noncomputable def c4553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f3f4002c00b0f100c3c3003c4cfd
noncomputable def c4553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff0cfc3f33fc3ff
noncomputable def c4553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4553tl c4553tr
noncomputable def c4553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4553t⟩
theorem c4553tl_closed : every (GhostNGram.checkLocal c4553M c4553S 1) c4553tl.values = true := by
  decide +kernel
theorem c4553tr_closed : every (GhostNGram.checkLocal c4553M c4553S 1) c4553tr.values = true := by
  decide +kernel
theorem c4553t_closed : every (GhostNGram.checkLocal c4553M c4553S 1) c4553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4553tl c4553tr (by decide +kernel) c4553tl_closed c4553tr_closed
noncomputable def c4553 : VerifiedNonhalting4 := ⟨c4553M,
  GhostNGram.check_neverHalts c4553M c4553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4553t_closed)⟩
noncomputable def c4554M : Machine 4 := unpackMachine4 18787997217
noncomputable def c4554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3f4c02f00b0f100c3c3003c4cfd
noncomputable def c4554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff0cfc3f33fc3ff
noncomputable def c4554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c4554tl c4554tr
noncomputable def c4554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4554t⟩
theorem c4554tl_closed : every (GhostNGram.checkLocal c4554M c4554S 1) c4554tl.values = true := by
  decide +kernel
theorem c4554tr_closed : every (GhostNGram.checkLocal c4554M c4554S 1) c4554tr.values = true := by
  decide +kernel
theorem c4554t_closed : every (GhostNGram.checkLocal c4554M c4554S 1) c4554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c4554tl c4554tr (by decide +kernel) c4554tl_closed c4554tr_closed
noncomputable def c4554 : VerifiedNonhalting4 := ⟨c4554M,
  GhostNGram.check_neverHalts c4554M c4554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4554t_closed)⟩
noncomputable def c4555M : Machine 4 := unpackMachine4 18788477217
noncomputable def c4555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf008c3d00c3c3003c7c3d
noncomputable def c4555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c4555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c4555tl c4555tr
noncomputable def c4555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4555t⟩
theorem c4555tl_closed : every (GhostNGram.checkLocal c4555M c4555S 1) c4555tl.values = true := by
  decide +kernel
theorem c4555tr_closed : every (GhostNGram.checkLocal c4555M c4555S 1) c4555tr.values = true := by
  decide +kernel
theorem c4555t_closed : every (GhostNGram.checkLocal c4555M c4555S 1) c4555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c4555tl c4555tr (by decide +kernel) c4555tl_closed c4555tr_closed
noncomputable def c4555 : VerifiedNonhalting4 := ⟨c4555M,
  GhostNGram.check_neverHalts c4555M c4555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4555t_closed)⟩
noncomputable def c4556M : Machine 4 := unpackMachine4 18788637217
noncomputable def c4556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff30fbcfdf0080f100c3c3033f7c3e
noncomputable def c4556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4556t⟩
theorem c4556t_closed : every (GhostNGram.checkLocal c4556M c4556S 1) c4556t.values = true := by
  decide +kernel
noncomputable def c4556 : VerifiedNonhalting4 := ⟨c4556M,
  GhostNGram.check_neverHalts c4556M c4556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4556t_closed)⟩
noncomputable def c4557M : Machine 4 := unpackMachine4 18788797217
noncomputable def c4557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcc3ff0ffcff30fbcfdf0080f100c3c3033f7c33
noncomputable def c4557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4557t⟩
theorem c4557t_closed : every (GhostNGram.checkLocal c4557M c4557S 1) c4557t.values = true := by
  decide +kernel
noncomputable def c4557 : VerifiedNonhalting4 := ⟨c4557M,
  GhostNGram.check_neverHalts c4557M c4557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4557t_closed)⟩
noncomputable def c4558M : Machine 4 := unpackMachine4 18789117217
noncomputable def c4558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30fbcfdf0c80f100c3c3033f7c33
noncomputable def c4558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4558t⟩
theorem c4558t_closed : every (GhostNGram.checkLocal c4558M c4558S 1) c4558t.values = true := by
  decide +kernel
noncomputable def c4558 : VerifiedNonhalting4 := ⟨c4558M,
  GhostNGram.check_neverHalts c4558M c4558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4558t_closed)⟩
noncomputable def c4559M : Machine 4 := unpackMachine4 18789277217
noncomputable def c4559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c4559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4559t⟩
theorem c4559t_closed : every (GhostNGram.checkLocal c4559M c4559S 1) c4559t.values = true := by
  decide +kernel
noncomputable def c4559 : VerifiedNonhalting4 := ⟨c4559M,
  GhostNGram.check_neverHalts c4559M c4559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4559t_closed)⟩
noncomputable def c4560M : Machine 4 := unpackMachine4 18789437217
noncomputable def c4560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30fbcfdf0c80f100c3c3033f7c33
noncomputable def c4560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4560t⟩
theorem c4560t_closed : every (GhostNGram.checkLocal c4560M c4560S 1) c4560t.values = true := by
  decide +kernel
noncomputable def c4560 : VerifiedNonhalting4 := ⟨c4560M,
  GhostNGram.check_neverHalts c4560M c4560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4560t_closed)⟩
noncomputable def c4561M : Machine 4 := unpackMachine4 18789597217
noncomputable def c4561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30fbcfdf0c80f100c3c3033f7c33
noncomputable def c4561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4561t⟩
theorem c4561t_closed : every (GhostNGram.checkLocal c4561M c4561S 1) c4561t.values = true := by
  decide +kernel
noncomputable def c4561 : VerifiedNonhalting4 := ⟨c4561M,
  GhostNGram.check_neverHalts c4561M c4561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4561t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
