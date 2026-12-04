import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c2356M : Machine 4 := unpackMachine4 12334637217
noncomputable def c2356tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x139d8e0cbd04e76f832f4139dddef7c04e76cbbdf0139dc1977c04e7601bdf0139d8def7c00000000060125380001804e76000df0139dbdef7c0
noncomputable def c2356tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9cbdef86d027377be1b4004de0ccd1027201be1b409c8def86d0012ca4b2c40048e0ccd12ad20000a0400000032815a4a000e074004be0ccd1
noncomputable def c2356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1348047260624) c2356tll c2356tlr
noncomputable def c2356trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5580004830001493120c09cddf0db20272cbc36c809cc194dca027201c36c809c8df0db20273065e1b56928000382000a000163809cbdf0db2
noncomputable def c2356trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12cbc199c0048df06670012f7c199c004ddf06670000f83289c0005e0ca272ad201c185c00032926170156383289c002c19492f
noncomputable def c2356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68764803) c2356trl c2356trr
noncomputable def c2356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42063558765) c2356tl c2356tr
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x20cbc1946524cbc2ef83df01be001c1977ddef7bde37bc037de0c7c1838300018000), (unpackWindows 7 3 5 0x4e405595690012b4940028000), c2356t⟩
theorem c2356tll_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356tll.values = true := by
  decide +kernel
theorem c2356tlr_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356tlr.values = true := by
  decide +kernel
theorem c2356tl_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1348047260624) c2356tll c2356tlr (by decide +kernel) c2356tll_closed c2356tlr_closed
theorem c2356trl_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356trl.values = true := by
  decide +kernel
theorem c2356trr_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356trr.values = true := by
  decide +kernel
theorem c2356tr_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68764803) c2356trl c2356trr (by decide +kernel) c2356trl_closed c2356trr_closed
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42063558765) c2356tl c2356tr (by decide +kernel) c2356tl_closed c2356tr_closed
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 16174637217
noncomputable def c2357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff0fbc3230fbc333334cf1f3c7c3100c3c3003c7ccd
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2357t⟩
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  decide +kernel
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 18734637217
noncomputable def c2358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340f100c3c30f0c7c0d
noncomputable def c2358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c2358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2358tl c2358tr
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2358t⟩
theorem c2358tl_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tl.values = true := by
  decide +kernel
theorem c2358tr_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tr.values = true := by
  decide +kernel
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2358tl c2358tr (by decide +kernel) c2358tl_closed c2358tr_closed
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 22574637217
noncomputable def c2359tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x945e79d5a15185379e79e7500945479d5a1518530d479e754614c00d478f400097563d1694614d479e79d400007563da252c91400035074014b0d43da2500000000314040000000003002451c00000c0052c90000050100000f699305400093da65131
noncomputable def c2359tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x94610d43d36b25185479d4d6c946179e7535b25185479e753c000979d58f4725184351e753c946179e79d4f14b2400d43c5c0000699309030000163da240c025150f6a1660001400002c38025179d5a13e0052c0000240c000550f6992f
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 196009422489346) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x1e79e51e78351e79e75479d50f68f69979d5800d47563c350f0000c0000), (unpackWindows 8 3 6 0x2518402510052c52c900024b245000140000), c2359t⟩
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359tl.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359tr.values = true := by
  decide +kernel
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 196009422489346) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 23854637217
noncomputable def c2360t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccfc333f3ccfffcfe0f3f8fcfe3c0cc303efc337f032003c40030fc0c3f0313c3340cfe
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2360t⟩
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360t.values = true := by
  decide +kernel
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 25134637217
noncomputable def c2361tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16928000382000a0001638004ce34a4d00131a52934004d294a4d0000000ca05692800371d0000000060125380001802ad20000a04004b671a35
noncomputable def c2361tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xae6ce2bc0004e349a700011a5269c00052949a72ad201b9a5c0003671697000138b520c000469348300014a4d20c0558dcd9a7
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232643) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x52948d2938d1cd9b67100dc37340018000), (unpackWindows 5 3 5 0xab2ad2b4940028000), c2361t⟩
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tl.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tr.values = true := by
  decide +kernel
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232643) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 25134677217
noncomputable def c2362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbcfd3ff40f100c3c30f0c4cfd
noncomputable def c2362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2362tl c2362tr
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2362t⟩
theorem c2362tl_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tl.values = true := by
  decide +kernel
theorem c2362tr_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tr.values = true := by
  decide +kernel
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2362tl c2362tr (by decide +kernel) c2362tl_closed c2362tr_closed
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 814693237
noncomputable def c2363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f303cccf300cc00c3c3000330cc
noncomputable def c2363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3230f8cfdf0c40f1c3c7cfd
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2363t⟩
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tl.values = true := by
  decide +kernel
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tr.values = true := by
  decide +kernel
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 814693337
noncomputable def c2364tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9be376ddb40ab480002812ae776de8f0055b6f4d4c9be201ddb400005358a1401563bd34900006b141800000000060125380001802ad201de850002de9ac2c
noncomputable def c2364tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x156000120c055d3589d3000bac516397378ef48ea5cdedbd23a8ab9de9a7e15a4a0000e097378eedbc500018a0ca056928003b9d5cdedbb6f14002800058e
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17a6a9ac5db700efac51b7a0ef46dda3bb40018000), (unpackWindows 7 3 5 0x55cd73780ab2ad2b4940028000), c2364t⟩
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tl.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tr.values = true := by
  decide +kernel
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 814693377
noncomputable def c2365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fdfc0c400f13c3f4f3cc000c3f0300cf33f3cc
noncomputable def c2365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f33c0cc33f33cfccff3e0c0f80f3e0fcfbff3e
noncomputable def c2365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2365tl c2365tr
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2365t⟩
theorem c2365tl_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tl.values = true := by
  decide +kernel
theorem c2365tr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tr.values = true := by
  decide +kernel
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2365tl c2365tr (by decide +kernel) c2365tl_closed c2365tr_closed
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 814693437
noncomputable def c2366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0c8c3e33f7c3103c7cfd3ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2366t⟩
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  decide +kernel
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 814693457
noncomputable def c2367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3333f7cfdf0cbffcf0c43fc00c3c303ff00f1
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2367t⟩
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367t.values = true := by
  decide +kernel
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 3374701217
noncomputable def c2368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f70fd33f7ff1cfc4ff1c0f7cf1c3c4cf1f0c4030f0c303103c43f1
noncomputable def c2368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff03fccffffbcfe3ffbc33f0fbc3230fbffdcff4ffd30c8cfe
noncomputable def c2368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2368tl c2368tr
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2368t⟩
theorem c2368tl_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tl.values = true := by
  decide +kernel
theorem c2368tr_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tr.values = true := by
  decide +kernel
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2368tl c2368tr (by decide +kernel) c2368tl_closed c2368tr_closed
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 4654701217
noncomputable def c2369tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7c3100c0c30f0c00f1
noncomputable def c2369tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c2369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2369tll c2369tlr
noncomputable def c2369trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffbcfecffb0fef0cb03e30f8cfe
noncomputable def c2369trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f30cfc33303cccf
noncomputable def c2369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2369trl c2369trr
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2369t⟩
theorem c2369tll_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tll.values = true := by
  decide +kernel
theorem c2369tlr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tlr.values = true := by
  decide +kernel
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2369tll c2369tlr (by decide +kernel) c2369tll_closed c2369tlr_closed
theorem c2369trl_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369trl.values = true := by
  decide +kernel
theorem c2369trr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369trr.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2369trl c2369trr (by decide +kernel) c2369trl_closed c2369trr_closed
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 5934701217
noncomputable def c2370tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7c3100c3c3030c40f1
noncomputable def c2370tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ffdfff43fdffc4cfdf3f73fd
noncomputable def c2370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2370tll c2370tlr
noncomputable def c2370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cfcf3f0cff03c0cff33c00fc0cfc33fff8cfef3f8ffe00cf00f
noncomputable def c2370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2370tl c2370tr
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2370t⟩
theorem c2370tll_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tll.values = true := by
  decide +kernel
theorem c2370tlr_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tlr.values = true := by
  decide +kernel
theorem c2370tl_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2370tll c2370tlr (by decide +kernel) c2370tll_closed c2370tlr_closed
theorem c2370tr_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tr.values = true := by
  decide +kernel
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2370tl c2370tr (by decide +kernel) c2370tl_closed c2370tr_closed
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 9774701217
noncomputable def c2371tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x558e6dba5000b36deab400036f569500010855a540005e156955a4a000e67400042ad28100017ab4a04ab480002810000000060125380001800000000ca04ab48073695
noncomputable def c2371tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15edbc215c057cdb78570156000120c057c210857015f784215c002c2157b6000b7855ed96928000382000b7842af4002b6f0abd000a0001638002b6f57b6
noncomputable def c2371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740362941) c2371tl c2371tr
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x136ddb7ade15842a01cdb785e10842039b40018000), (unpackWindows 5 3 5 0xab2ad2b4940028000), c2371t⟩
theorem c2371tl_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tl.values = true := by
  decide +kernel
theorem c2371tr_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tr.values = true := by
  decide +kernel
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740362941) c2371tl c2371tr (by decide +kernel) c2371tl_closed c2371tr_closed
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 11054701217
noncomputable def c2372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff7c32f3f43fd3ff43f1f0f7c3100c3c3003c4cfd
noncomputable def c2372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fcf3ffcfc0f33f8ffef0f8f3efcfbc33
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2372t⟩
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tl.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tr.values = true := by
  decide +kernel
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 12334701217
noncomputable def c2373tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1535b140452c900000501000000003140400006d73450125f855755752097e16dd55d480000000000c0091470000030025f8400d5752097e154d6dd48
noncomputable def c2373tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x97c355d561400096d261f3900025575535f400096dd54d7d00001d54d6c94000554d6d72d00000d6d73454b2450000d51d0052c354d6c94000955261f39
noncomputable def c2373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91023245397269) c2373tll c2373tlr
noncomputable def c2373trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x52c0000240c025f35b4a16200014354d45b800057553516e00014d6d744d8025f0d54a1620097cd6dd5614b245000007020001400002c38025f7554a162
noncomputable def c2373trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x15154d6d25f000143552611c00057554984700014d6d2611c015155d55237000015498385c00006d260e170054400d548dc01516dd55237
noncomputable def c2373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1233357059) c2373trl c2373trr
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2609013806469) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 6 0xd6dd75574355d54d6db49855260d6d76dd55575500354d6d275548355275534354d0000c0000), (unpackWindows 7 3 6 0x25f0052c52c900024b245000140000), c2373t⟩
theorem c2373tll_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373tll.values = true := by
  decide +kernel
theorem c2373tlr_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373tlr.values = true := by
  decide +kernel
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91023245397269) c2373tll c2373tlr (by decide +kernel) c2373tll_closed c2373tlr_closed
theorem c2373trl_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373trl.values = true := by
  decide +kernel
theorem c2373trr_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373trr.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1233357059) c2373trl c2373trr (by decide +kernel) c2373trl_closed c2373trr_closed
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2609013806469) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 16174701217
noncomputable def c2374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f40f100c3c30f0c43f1
noncomputable def c2374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fccfefff7c3230f8ffe
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2374t⟩
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tl.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tr.values = true := by
  decide +kernel
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 17454701217
noncomputable def c2375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffd03c43f100c3c30f0c4cfd
noncomputable def c2375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcfff3f8ffe30fbc3e33fbffe
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2375t⟩
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tl.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tr.values = true := by
  decide +kernel
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 18734701217
noncomputable def c2376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff40f100c3c30f0c43f1
noncomputable def c2376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcffef0c8c3e33fbc33
noncomputable def c2376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2376tl c2376tr
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2376t⟩
theorem c2376tl_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tl.values = true := by
  decide +kernel
theorem c2376tr_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tr.values = true := by
  decide +kernel
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2376tl c2376tr (by decide +kernel) c2376tl_closed c2376tr_closed
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 22574701217
noncomputable def c2377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff40f100c3c30f0c43f1
noncomputable def c2377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcffef0c8c3e33fbc33
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2377t⟩
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tl.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tr.values = true := by
  decide +kernel
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 23854701217
noncomputable def c2378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffd03c43f100c3c30f0c4cfd
noncomputable def c2378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffe30f8cfef3fbffe
noncomputable def c2378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2378tl c2378tr
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2378t⟩
theorem c2378tl_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tl.values = true := by
  decide +kernel
theorem c2378tr_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tr.values = true := by
  decide +kernel
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2378tl c2378tr (by decide +kernel) c2378tl_closed c2378tr_closed
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 25134701217
noncomputable def c2379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdf0cbcfd0ff4ffd03c43f100c3c30f0c4cfd
noncomputable def c2379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f33f8ffef0cccff
noncomputable def c2379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2379tl c2379tr
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2379t⟩
theorem c2379tl_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tl.values = true := by
  decide +kernel
theorem c2379tr_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tr.values = true := by
  decide +kernel
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2379tl c2379tr (by decide +kernel) c2379tl_closed c2379tr_closed
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 4654709217
noncomputable def c2380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e33f7cfdf0c80f100c3c30f0c70f1
noncomputable def c2380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fffe0ffb3fe3ff8c33
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2380t⟩
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tl.values = true := by
  decide +kernel
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tr.values = true := by
  decide +kernel
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 5934709217
noncomputable def c2381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3c4cfdf3f7c3100c3c3030c40f1
noncomputable def c2381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cf00f333fffe0ffb3fe3ff8033
noncomputable def c2381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2381tl c2381tr
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2381t⟩
theorem c2381tl_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tl.values = true := by
  decide +kernel
theorem c2381tr_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tr.values = true := by
  decide +kernel
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2381tl c2381tr (by decide +kernel) c2381tl_closed c2381tr_closed
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 11054709217
noncomputable def c2382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf8f3ef0c8c3ef0fbc3d33f7c3100c3c3003c7cfd
noncomputable def c2382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccf3f3cfc0f3ffbffe33fbcfe0ffbc33
noncomputable def c2382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2382tl c2382tr
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2382t⟩
theorem c2382tl_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382tl.values = true := by
  decide +kernel
theorem c2382tr_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382tr.values = true := by
  decide +kernel
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2382tl c2382tr (by decide +kernel) c2382tl_closed c2382tr_closed
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 12334709217
noncomputable def c2383tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ad20000a0400000032814efb9ce73013be8e14cd84efb98533613bec299cc04efa3ce73013be8003cc00000000060125380001804efa01e73013bed339cc0
noncomputable def c2383tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800058e2ad201cda5809dd3399f502779ce67d56928000382027601e67d409dc2999f500134b536e40048e14dd90013985376409d8f399f5
noncomputable def c2383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1551154297245) c2383tll c2383tlr
noncomputable def c2383trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x14b51c5c0558e14b270156000120c0005a8e48300010a5920c0048f336ee00134ccdbb809de730ed202763cc3b4809dd330ed202770a5bb48004e7336ee
noncomputable def c2383trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x96d33984f025b9ce613c096807984f025b0a6613c0968f3984f00134cc28dc004e730a37000b0a5a8bcab48070a3700123cc28dd696800384f
noncomputable def c2383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107039527) c2383trl c2383trr
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42279046866) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x19ce699c8f39853201e614b52d4cc28385339853301e6001c00018000), (unpackWindows 7 3 5 0x4ec05595690012b4940028000), c2383t⟩
theorem c2383tll_closed : every (GhostNGram.checkLocal c2383M c2383S 2) c2383tll.values = true := by
  decide +kernel
theorem c2383tlr_closed : every (GhostNGram.checkLocal c2383M c2383S 2) c2383tlr.values = true := by
  decide +kernel
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 2) c2383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1551154297245) c2383tll c2383tlr (by decide +kernel) c2383tll_closed c2383tlr_closed
theorem c2383trl_closed : every (GhostNGram.checkLocal c2383M c2383S 2) c2383trl.values = true := by
  decide +kernel
theorem c2383trr_closed : every (GhostNGram.checkLocal c2383M c2383S 2) c2383trr.values = true := by
  decide +kernel
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 2) c2383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107039527) c2383trl c2383trr (by decide +kernel) c2383trl_closed c2383trr_closed
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 2) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42279046866) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 16174709217
noncomputable def c2384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c2384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2384t⟩
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tl.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tr.values = true := by
  decide +kernel
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 17454709217
noncomputable def c2385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccff3ffbc3e0ffbffef0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2385t⟩
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385t.values = true := by
  decide +kernel
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 18734709217
noncomputable def c2386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfffff83fe3ffbc33f0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2386t⟩
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  decide +kernel
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 23854709217
noncomputable def c2387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc33f0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2387t⟩
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  decide +kernel
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 25134709217
noncomputable def c2388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3f4ffdf0c80f100c3c30f0c4cfd
noncomputable def c2388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f33ffbffef0cccff
noncomputable def c2388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2388tl c2388tr
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2388t⟩
theorem c2388tl_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tl.values = true := by
  decide +kernel
theorem c2388tr_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tr.values = true := by
  decide +kernel
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2388tl c2388tr (by decide +kernel) c2388tl_closed c2388tr_closed
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 4654717217
noncomputable def c2389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cbc32c3f4cfdf3f40f1c3c7c3000c0c30f0c40fd
noncomputable def c2389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf303c3cfcf3f3f33fcfc3303fb0fe0fcfff3
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2389t⟩
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tl.values = true := by
  decide +kernel
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tr.values = true := by
  decide +kernel
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 5934717217
noncomputable def c2390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3c4cfdf3f7c3100c3c3030c40f1
noncomputable def c2390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf00cfc33003f0cf
noncomputable def c2390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2390tl c2390tr
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2390t⟩
theorem c2390tl_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tl.values = true := by
  decide +kernel
theorem c2390tr_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tr.values = true := by
  decide +kernel
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2390tl c2390tr (by decide +kernel) c2390tl_closed c2390tr_closed
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 11054717217
noncomputable def c2391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c83323ff7cfd0ff7ffdf0f7c3103c4cf000c3c303fc0cfd
noncomputable def c2391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fff3333c3cf0fcccf3f3cff3e0cf8f3ef0ccff3
noncomputable def c2391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2391tl c2391tr
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2391t⟩
theorem c2391tl_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tl.values = true := by
  decide +kernel
theorem c2391tr_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tr.values = true := by
  decide +kernel
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2391tl c2391tr (by decide +kernel) c2391tl_closed c2391tr_closed
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 17454717217
noncomputable def c2392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0cccfef3fbc3ff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2392t⟩
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  decide +kernel
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 18734717217
noncomputable def c2393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2393t⟩
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  decide +kernel
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 22574717217
noncomputable def c2394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffd03c43f100c3c30f0c4cfd
noncomputable def c2394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cc3f330f8cfe3ffbc3f
noncomputable def c2394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2394tl c2394tr
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2394t⟩
theorem c2394tl_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tl.values = true := by
  decide +kernel
theorem c2394tr_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tr.values = true := by
  decide +kernel
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2394tl c2394tr (by decide +kernel) c2394tl_closed c2394tr_closed
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 23854717217
noncomputable def c2395t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcffc33ff3cffffffe0fff8fffe3c0cc303efc3f7f032003c40030fc0c3f0313c3f40ffe
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2395t⟩
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395t.values = true := by
  decide +kernel
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 815413257
noncomputable def c2396tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330c3c33c0cfcc0c0c0c30330ccc0c3000c3030f0c0f30
noncomputable def c2396tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc7f31ff33031f0c43cccf30ccc03330ccf330fcc
noncomputable def c2396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2396tll c2396tlr
noncomputable def c2396trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340cdcc37f0dc33700df037cf1c3c4cf1003430d
noncomputable def c2396trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccfcf33cfbf3ef0cfcf230fbf32f0c8f3233cbc3e
noncomputable def c2396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2396trl c2396trr
noncomputable def c2396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2396tl c2396tr
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2396t⟩
theorem c2396tll_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tll.values = true := by
  decide +kernel
theorem c2396tlr_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tlr.values = true := by
  decide +kernel
theorem c2396tl_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2396tll c2396tlr (by decide +kernel) c2396tll_closed c2396tlr_closed
theorem c2396trl_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396trl.values = true := by
  decide +kernel
theorem c2396trr_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396trr.values = true := by
  decide +kernel
theorem c2396tr_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2396trl c2396trr (by decide +kernel) c2396trl_closed c2396trr_closed
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2396tl c2396tr (by decide +kernel) c2396tl_closed c2396tr_closed
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 11055365297
noncomputable def c2397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f0c40f10fc4ccc00c00f00333ccc
noncomputable def c2397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00fc03ccfef0c8c3ef0fbc33
noncomputable def c2397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2397tl c2397tr
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2397t⟩
theorem c2397tl_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tl.values = true := by
  decide +kernel
theorem c2397tr_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tr.values = true := by
  decide +kernel
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2397tl c2397tr (by decide +kernel) c2397tl_closed c2397tr_closed
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 23855365297
noncomputable def c2398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff2f3c83f2f0c80f10fc4cf2ff303cc3f30ccc00c03f0f333c31
noncomputable def c2398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfffffff3fc0ffc3fc3ffc0ffffef0cfcfe30f8cfe3ffbc3f
noncomputable def c2398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2398tl c2398tr
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2398t⟩
theorem c2398tl_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tl.values = true := by
  decide +kernel
theorem c2398tr_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tr.values = true := by
  decide +kernel
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2398tl c2398tr (by decide +kernel) c2398tl_closed c2398tr_closed
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 815365337
noncomputable def c2399tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55c9f2b442ad20000a04002be56a2c2ae2793e4d0ab8be4f93400012b5245005580f2b24000000006000005a921802ad2001e4500029e56a2c
noncomputable def c2399tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1572b5232d71680f27da5c5b27c9f6805580004835a4a0000e08002800058e0001490ca04ab89e566d12ae2f959b44002da9258e
noncomputable def c2399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2399tl c2399tr
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1f2b1e5695a96a4a4f900f27c9e793c0038000), (unpackWindows 5 3 5 0x1571015655a40028000), c2399t⟩
theorem c2399tl_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tl.values = true := by
  decide +kernel
theorem c2399tr_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tr.values = true := by
  decide +kernel
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2399tl c2399tr (by decide +kernel) c2399tl_closed c2399tr_closed
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 815381357
noncomputable def c2400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0cff0dcc34f0df0c80f1c3c7ccc00c0cccf0c430d
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2400t⟩
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  decide +kernel
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 815397357
noncomputable def c2401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03c70f13034c3100c0cccf333c31
noncomputable def c2401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303ccc3e3c37f0df0cb033
noncomputable def c2401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2401tl c2401tr
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2401t⟩
theorem c2401tl_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tl.values = true := by
  decide +kernel
theorem c2401tr_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tr.values = true := by
  decide +kernel
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2401tl c2401tr (by decide +kernel) c2401tl_closed c2401tr_closed
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 815413357
noncomputable def c2402tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a032810000ec5a054abacdd37342ad20000a040000003281000a7762cb0002cdd8b2c0000000060000062d01802ad2001dc50aba9dd3734
noncomputable def c2402tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x156ec5ab0d75680ee9e25d5ae9ba78805580004835a4a0000e08002800058e0156e9bb154aba9dd86d92aeb3761b64002e2d058e
noncomputable def c2402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22952209445) c2402tl c2402tr
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26ec1dd8762d374cee9e2d074dc03b80038000), (unpackWindows 5 3 5 0x1575015655a40028000), c2402t⟩
theorem c2402tl_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402tl.values = true := by
  decide +kernel
theorem c2402tr_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402tr.values = true := by
  decide +kernel
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22952209445) c2402tl c2402tr (by decide +kernel) c2402tl_closed c2402tr_closed
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 815429357
noncomputable def c2403tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30dfc0cbf0f10cc34f30dfc0c400f1000c0f0ccfc330f0f1
noncomputable def c2403tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcccff0330ccccf3333f0fbfc3efc0f80c3e0f0f8f033
noncomputable def c2403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2403tl c2403tr
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2403t⟩
theorem c2403tl_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403tl.values = true := by
  decide +kernel
theorem c2403tr_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403tr.values = true := by
  decide +kernel
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2403tl c2403tr (by decide +kernel) c2403tl_closed c2403tr_closed
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 815461357
noncomputable def c2404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc33f0c8f3dfcf4c3ef3c40f133c7ccc00c0cccf0c433d
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2404t⟩
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404t.values = true := by
  decide +kernel
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 815477357
noncomputable def c2405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330fbf3df0cbc330cf40f1f0f7ccc00c0cccf0c4f3d
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2405t⟩
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405t.values = true := by
  decide +kernel
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 815373377
noncomputable def c2406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c4cf1f3c7ccc00c30303333c31
noncomputable def c2406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c2406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2406tl c2406tr
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2406t⟩
theorem c2406tl_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tl.values = true := by
  decide +kernel
theorem c2406tr_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tr.values = true := by
  decide +kernel
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2406tl c2406tr (by decide +kernel) c2406tl_closed c2406tr_closed
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 815381377
noncomputable def c2407tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c031cf330fcccff333f0cc000c3c0cc3c3303ccc
noncomputable def c2407tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0323cc37f30dcc0c8f00d003c7c0f1f33c7f00d
noncomputable def c2407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c2407tll c2407tlr
noncomputable def c2407trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33e0ccfb333e3ccf8033efccc8303ecc0fbc33e
noncomputable def c2407trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3cf3cf33f3cff0f30c3cf30f33c3cc3cf3
noncomputable def c2407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2407trl c2407trr
noncomputable def c2407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c2407tl c2407tr
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2407t⟩
theorem c2407tll_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tll.values = true := by
  decide +kernel
theorem c2407tlr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tlr.values = true := by
  decide +kernel
theorem c2407tl_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c2407tll c2407tlr (by decide +kernel) c2407tll_closed c2407tlr_closed
theorem c2407trl_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407trl.values = true := by
  decide +kernel
theorem c2407trr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407trr.values = true := by
  decide +kernel
theorem c2407tr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2407trl c2407trr (by decide +kernel) c2407trl_closed c2407trr_closed
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c2407tl c2407tr (by decide +kernel) c2407tl_closed c2407tr_closed
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 815397377
noncomputable def c2408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c70f1f034c3100c0cccf333c31
noncomputable def c2408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cff3e0cfb33e3cfb033
noncomputable def c2408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2408tl c2408tr
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2408t⟩
theorem c2408tl_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408tl.values = true := by
  decide +kernel
theorem c2408tr_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408tr.values = true := by
  decide +kernel
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2408tl c2408tr (by decide +kernel) c2408tl_closed c2408tr_closed
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 815413377
noncomputable def c2409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0c40f1f034ccc00c0c0cf033ccc
noncomputable def c2409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c2409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2409tl c2409tr
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2409t⟩
theorem c2409tl_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tl.values = true := by
  decide +kernel
theorem c2409tr_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tr.values = true := by
  decide +kernel
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2409tl c2409tr (by decide +kernel) c2409tl_closed c2409tr_closed
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 815429377
noncomputable def c2410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33cfbc3e0cfbf3ef0c80f1f037ccc00c0cccf0c4c3e
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2410t⟩
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410t.values = true := by
  decide +kernel
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 815453377
noncomputable def c2411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4ccc00c3c30f033ccc
noncomputable def c2411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfbc3333cc33ef0c8c3ef0f8f3e
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2411t⟩
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tl.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tr.values = true := by
  decide +kernel
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 815461377
noncomputable def c2412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fcf833e3cfbc33f0c80f1f0f7ccc00c0cccf0c4c3e
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2412t⟩
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412t.values = true := by
  decide +kernel
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 815469377
noncomputable def c2413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fcf833e3cfbc33f0c80f1f0f7ccc00c0cccf0c4c3e
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2413t⟩
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  decide +kernel
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 815477377
noncomputable def c2414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fcf833e3cfbc33f0c80f1f0f7ccc00c0cccf0c4c3e
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2414t⟩
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  decide +kernel
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 815493377
noncomputable def c2415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fcf833e3cfbc33f0c80f1f0f7ccc00c0cccf0c4c3e
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2415t⟩
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  decide +kernel
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 2095365397
noncomputable def c2416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7c3103c4cf1c3c0ccc00c303003c3ccc
noncomputable def c2416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc33f03c30ff0f8cfeffc7c3230fbcfe
noncomputable def c2416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2416tl c2416tr
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2416t⟩
theorem c2416tl_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tl.values = true := by
  decide +kernel
theorem c2416tr_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tr.values = true := by
  decide +kernel
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2416tl c2416tr (by decide +kernel) c2416tl_closed c2416tr_closed
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 3375365397
noncomputable def c2417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f30fbc33cc3c0f1c3c7ccc00c0cccf0c7c32
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2417t⟩
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417t.values = true := by
  decide +kernel
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 8495365397
noncomputable def c2418tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4a032812af27751b24abcddd77342ad20000a040000003281000a77524b0002ddd492c0000000060000052501802ad2001dc50abc9dd7734
noncomputable def c2418tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x156ebba99c0003a92817015603ba89c055ba92cc35e5a03baf49796baeebd25a4a0000e08002800058e000b49416380558000483
noncomputable def c2418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737893238473) c2418tl c2418tr
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2eeb9dd7bba87751d49525075dc03b80038000), (unpackWindows 5 3 5 0x1579015655a40028000), c2418t⟩
theorem c2418tl_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418tl.values = true := by
  decide +kernel
theorem c2418tr_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418tr.values = true := by
  decide +kernel
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737893238473) c2418tl c2418tr (by decide +kernel) c2418tl_closed c2418tr_closed
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 11055365397
noncomputable def c2419tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03e030fbf0f1fc0c8303efc0c400f1000c0f0ccfc330f0f1
noncomputable def c2419tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3ff3330cc3cf30ffc0cc33333f0fbfc3e3c0ccf333
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2419t⟩
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tl.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tr.values = true := by
  decide +kernel
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 12335365397
noncomputable def c2420tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5a4a0000e08002800058e001396baf44004ba92bc10012d6baf44004d32ebd12ad20000a04004d32d75c0012ea65d70004b5ad75c00000000600ab48007714001396b5d700000003281
noncomputable def c2420tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x14cba89c0029dd492f0000d6ba89c0003a92817015603ba89c00065aea270000d75120c05580004830001494120c09bba996ba026f96b5ae809bd32d6ba026e775332800065d4483
noncomputable def c2420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41797998266) c2420tl c2420tr
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x75327751d49532ecb5cd6b8077532dcb5ad6b40038000), (unpackWindows 5 3 5 0xab2ad200240028000), c2420t⟩
theorem c2420tl_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tl.values = true := by
  decide +kernel
theorem c2420tr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tr.values = true := by
  decide +kernel
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41797998266) c2420tl c2420tr (by decide +kernel) c2420tl_closed c2420tr_closed
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 16175365397
noncomputable def c2421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ccc3ef0f833ff3c40f133c7ccc00c0cccf0c7c32
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2421t⟩
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421t.values = true := by
  decide +kernel
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 17455365397
noncomputable def c2422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c8ff103c4cf1f0c8fccff33ccc00c0ccc0f33c31
noncomputable def c2422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3ff0fc33ffcffffef0cfc3effc8c3ef3f8333
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2422t⟩
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tl.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tr.values = true := by
  decide +kernel
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 21295365397
noncomputable def c2423tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1078ca04002d61582c2ad20000a0400000032812ad2001d8500029d9382c000000006000004e0f1800001583c600002ce1582c
noncomputable def c2423tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55c2b0abf00010ac1e5c05580ec9a70156c9c2afc0558000483000a0001638002ce0f58e000b583d6380003270797
noncomputable def c2423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1551154283394) c2423tl c2423tr
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b0ace153b270ac1938560f9c1e03b00038000), (unpackWindows 4 3 5 0x15655a40028000), c2423t⟩
theorem c2423tl_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423tl.values = true := by
  decide +kernel
theorem c2423tr_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423tr.values = true := by
  decide +kernel
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1551154283394) c2423tl c2423tr (by decide +kernel) c2423tl_closed c2423tr_closed
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 23855365397
noncomputable def c2424t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33f0ccfcf33fff3f83cfe3f3f8f0330c0f800f1fc0cbf0cc000c0f0ccfc0c40cfe
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2424t⟩
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424t.values = true := by
  decide +kernel
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 815413437
noncomputable def c2425tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff00cfc0f3f0fcfc0f0f0000c3f03003cc3f0f0
noncomputable def c2425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3c03cf03f3c3fcf0f33cfffc3f03c0ccf3f33c
noncomputable def c2425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2425tll c2425tlr
noncomputable def c2425trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cdfc33433cd3cf340cf1fc3f3f031003c4f0cd
noncomputable def c2425trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff30fcf8f0333cfcff0320ff34ffcdfff34303e
noncomputable def c2425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2425trl c2425trr
noncomputable def c2425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c2425tl c2425tr
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2425t⟩
theorem c2425tll_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tll.values = true := by
  decide +kernel
theorem c2425tlr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tlr.values = true := by
  decide +kernel
theorem c2425tl_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2425tll c2425tlr (by decide +kernel) c2425tll_closed c2425tlr_closed
theorem c2425trl_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425trl.values = true := by
  decide +kernel
theorem c2425trr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425trr.values = true := by
  decide +kernel
theorem c2425tr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2425trl c2425trr (by decide +kernel) c2425trl_closed c2425trr_closed
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c2425tl c2425tr (by decide +kernel) c2425tl_closed c2425tr_closed
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 815429437
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf0c40f1f034cfc00c3c30f0f3cfc
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfbc3333cc33ef0c8c3ef0f8f3e
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 815493437
noncomputable def c2427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0c8c3e33f7c3103c7cfd3ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2427t⟩
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  decide +kernel
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 5935365537
noncomputable def c2428tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa77d66b005580efaa4632003bea91904800779400000000600000566f1802ad2001de500003eb3794
noncomputable def c2428tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5b18fadf2c4ab63eb7cb1cad8fadf2c40000003281631877d6f00ab4800028164120000a040004de3281
noncomputable def c2428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1565010123712) c2428tll c2428tlr
noncomputable def c2428tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5b1803bd95cab61df564f665603bd95d8c6000763f6318000207f2b6000763f0156facd8fd8c80000483633277d57780558000483000b59bd6396928000382824a0000e08002800058e5b3277d57796c6000081f
noncomputable def c2428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702483426481) c2428tl c2428tr
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xefabeb3acde03bc0038000), (unpackWindows 13 3 5 0x31995b32c6418c62d8ccad855b199580ab641255a40028000), c2428t⟩
theorem c2428tll_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428tll.values = true := by
  decide +kernel
theorem c2428tlr_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428tlr.values = true := by
  decide +kernel
theorem c2428tl_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1565010123712) c2428tll c2428tlr (by decide +kernel) c2428tll_closed c2428tlr_closed
theorem c2428tr_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428tr.values = true := by
  decide +kernel
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702483426481) c2428tl c2428tr (by decide +kernel) c2428tl_closed c2428tr_closed
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 8495365537
noncomputable def c2429tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc0fff0f3fc033f033fcfcff03f3c3c3f00ff0000c003f00ccf3f0fc
noncomputable def c2429tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3cf0cf0fff8f0333f33ff0320c0f800f1ffff3f03103fc433fe
noncomputable def c2429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c2429tl c2429tr
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c2429t⟩
theorem c2429tl_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tl.values = true := by
  decide +kernel
theorem c2429tr_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tr.values = true := by
  decide +kernel
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c2429tl c2429tr (by decide +kernel) c2429tl_closed c2429tr_closed
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 12335365537
noncomputable def c2430tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa77de6b005580efba40000cdbee90ab48007794000000006000005e6f1800001b7dc6000003ef3794
noncomputable def c2430tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5a4a0000e08004bd94cc1001336533040004de32810013366df90ab480002810000000ca040003ee3281
noncomputable def c2430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1272559588) c2430tll c2430tlr
noncomputable def c2430tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x156cdbd97c055bef363f015603bd97c002edeca2f0001365205c0029deca2f000b79b28bc0003290483027379b37480558000483027277b3748002de6f58e000a77dd638002edf758e0273b7b37480003d94817
noncomputable def c2430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c2430tl c2430tr
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1366decdedf73bef3651eca3ef366df79bc077de6cdbd877b00038000), (unpackWindows 5 3 5 0xab2ad200240028000), c2430t⟩
theorem c2430tll_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tll.values = true := by
  decide +kernel
theorem c2430tlr_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tlr.values = true := by
  decide +kernel
theorem c2430tl_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1272559588) c2430tll c2430tlr (by decide +kernel) c2430tll_closed c2430tlr_closed
theorem c2430tr_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tr.values = true := by
  decide +kernel
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c2430tl c2430tr (by decide +kernel) c2430tl_closed c2430tr_closed
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 14895365537
noncomputable def c2431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffc3fff0f3fcfcff00ffc3c3f3f0fc000c00ff0fc0f033fc
noncomputable def c2431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ffe3c0ccf0fffc0c8303efc0c400f103fc433fe
noncomputable def c2431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2431tl c2431tr
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2431t⟩
theorem c2431tl_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431tl.values = true := by
  decide +kernel
theorem c2431tr_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431tr.values = true := by
  decide +kernel
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2431tl c2431tr (by decide +kernel) c2431tl_closed c2431tr_closed
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 17455365537
noncomputable def c2432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c2432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcfff3f8ffe30fbc3e33fbffe
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2432t⟩
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tl.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tr.values = true := by
  decide +kernel
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 18735365537
noncomputable def c2433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c7cfc00c03f033f03fc
noncomputable def c2433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcffef0c8c3e33fbc33
noncomputable def c2433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2433tl c2433tr
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2433t⟩
theorem c2433tl_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tl.values = true := by
  decide +kernel
theorem c2433tr_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tr.values = true := by
  decide +kernel
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2433tl c2433tr (by decide +kernel) c2433tl_closed c2433tr_closed
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 21295365537
noncomputable def c2434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c7cfc00c03f033f03fc
noncomputable def c2434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcffef0c8c3e33fbc33
noncomputable def c2434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2434tl c2434tr
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2434t⟩
theorem c2434tl_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tl.values = true := by
  decide +kernel
theorem c2434tr_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tr.values = true := by
  decide +kernel
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2434tl c2434tr (by decide +kernel) c2434tl_closed c2434tr_closed
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 23855365537
noncomputable def c2435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c2435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffe30f8cfef3fbffe
noncomputable def c2435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2435tl c2435tr
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2435t⟩
theorem c2435tl_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435tl.values = true := by
  decide +kernel
theorem c2435tr_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435tr.values = true := by
  decide +kernel
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2435tl c2435tr (by decide +kernel) c2435tl_closed c2435tr_closed
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 815413557
noncomputable def c2436tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11e5e45405580f1e250001790ca04ab480002810000000ca040006f11281015fc6337500029e3cbac015ec633750ab480078940000000060000072f21800000cde2250055c78cdd4
noncomputable def c2436tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x57b19bae3015fc66eb8c0558000483000bcbc9638002b3787c601571e5eb2cafac78c66d5a4a0000e08afab18c66d000ac66f0f4aba9e3c65d2bebc6319b4002800058e
noncomputable def c2436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 790215725) c2436tl c2436tr
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x3c79c66d8cdb3788f2fcbc8078c78ce318c6300038000), (unpackWindows 5 3 5 0xaf015655a40028000), c2436t⟩
theorem c2436tl_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436tl.values = true := by
  decide +kernel
theorem c2436tr_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436tr.values = true := by
  decide +kernel
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 790215725) c2436tl c2436tr (by decide +kernel) c2436tl_closed c2436tr_closed
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 815429557
noncomputable def c2437tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f8f03efcf3433cd3cf37f0323c33400f1fc037f0fc000c0f0fcfc0c7f0cd
noncomputable def c2437tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f3fc3cff0333c3cc33f3ffcf83f3e3fcfbf33e0ccf8f33e03cf8f033
noncomputable def c2437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2437tl c2437tr
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2437t⟩
theorem c2437tl_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tl.values = true := by
  decide +kernel
theorem c2437tr_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tr.values = true := by
  decide +kernel
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2437tl c2437tr (by decide +kernel) c2437tl_closed c2437tr_closed
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 815453557
noncomputable def c2438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0ccffdfff7c32f0c40f100c0cfcf3f03fd
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2438t⟩
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438t.values = true := by
  decide +kernel
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 815461557
noncomputable def c2439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33fff43fd3ff7c3233f40f1f0f7cfc00c0cfcf0c7cfd
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2439t⟩
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  decide +kernel
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 2095365577
noncomputable def c2440tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f303c00c30300fc30fc
noncomputable def c2440tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbcf10fc40f13ff3ffcf0c4cf1
noncomputable def c2440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2440tll c2440tlr
noncomputable def c2440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ffffbc33333c3fef0f8cfeffcbcf20fc8ff230f8ffe
noncomputable def c2440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2440tl c2440tr
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2440t⟩
theorem c2440tll_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tll.values = true := by
  decide +kernel
theorem c2440tlr_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tlr.values = true := by
  decide +kernel
theorem c2440tl_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2440tll c2440tlr (by decide +kernel) c2440tll_closed c2440tlr_closed
theorem c2440tr_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tr.values = true := by
  decide +kernel
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2440tl c2440tr (by decide +kernel) c2440tl_closed c2440tr_closed
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 4655365577
noncomputable def c2441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb0f1f0cbc3100c0cfcf3f00f1
noncomputable def c2441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fffe0ffb3fe3ff8c33
noncomputable def c2441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2441tl c2441tr
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2441t⟩
theorem c2441tl_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441tl.values = true := by
  decide +kernel
theorem c2441tr_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441tr.values = true := by
  decide +kernel
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2441tl c2441tr (by decide +kernel) c2441tl_closed c2441tr_closed
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 5935365577
noncomputable def c2442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c70f1f0c8c3100c0cfcf3f3c31
noncomputable def c2442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c033cff8ffefffbc33
noncomputable def c2442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2442tl c2442tr
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2442t⟩
theorem c2442tl_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tl.values = true := by
  decide +kernel
theorem c2442tr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tr.values = true := by
  decide +kernel
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2442tl c2442tr (by decide +kernel) c2442tl_closed c2442tr_closed
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 8495365577
noncomputable def c2443tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc654e0800049953820001538ca04ab480002810000000ca056928000382000a7632b70000318cac400015932b10ab480077940000000060000032a7180000acacaab005580ecae4
noncomputable def c2443tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8b18c6570022cac995c05b80ec6570157265647cabc800763f0022763195c0029d95bae0156000120c0005655896000aca9d6380003195896015603bf298055b19591f
noncomputable def c2443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c2443tl c2443tr
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24cab195656559318c61d8c01d8ca9c0038000), (unpackWindows 4 3 5 0x15655a40028000), c2443t⟩
theorem c2443tl_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443tl.values = true := by
  decide +kernel
theorem c2443tr_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443tr.values = true := by
  decide +kernel
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c2443tl c2443tr (by decide +kernel) c2443tl_closed c2443tr_closed
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 12335365577
noncomputable def c2444tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x672faa6015603bea980004b2faa65a4a0000e08004cb2cbc900139cb2f24002800058e0000000ca04004e7397dc2ad20000a04004b2597dc00000000600ab4800779400132ce5f70004b252bc1
noncomputable def c2444tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x672c957015603b255c0004b2c957002b2ce58fcaba800763f002ac9658fc00ae73963f0000c94a05c0004a504830001964920c09b9d92cca026f2ce72c809be739cb20156000120c0029d9292f
noncomputable def c2444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41794510002) c2444tl c2444tr
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x339ccb3964b2c948ec9672c965803b00038000), (unpackWindows 5 3 5 0xab2ad200240028000), c2444t⟩
theorem c2444tl_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444tl.values = true := by
  decide +kernel
theorem c2444tr_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444tr.values = true := by
  decide +kernel
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41794510002) c2444tl c2444tr (by decide +kernel) c2444tl_closed c2444tr_closed
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 17455365577
noncomputable def c2445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc3330f80f1f0cbcfc00c0cfcf0c7c3e
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2445t⟩
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445t.values = true := by
  decide +kernel
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 18735365577
noncomputable def c2446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ccffefffbc3f30f80f1f0cbcfc00c0cfcf0c43fe
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2446t⟩
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446t.values = true := by
  decide +kernel
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 21295365577
noncomputable def c2447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f0cbffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c2447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffe30f8cfe0ffbc33
noncomputable def c2447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2447tl c2447tr
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2447t⟩
theorem c2447tl_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447tl.values = true := by
  decide +kernel
theorem c2447tr_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447tr.values = true := by
  decide +kernel
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2447tl c2447tr (by decide +kernel) c2447tl_closed c2447tr_closed
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 23855365577
noncomputable def c2448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef0cc0f1f0cbcfc00c0cfcf0c4c3e
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2448t⟩
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448t.values = true := by
  decide +kernel
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 5935365597
noncomputable def c2449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c70f1f0c8c3100c0cfcf3f3c31
noncomputable def c2449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cff0cc00f033c3cf
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2449t⟩
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tl.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tr.values = true := by
  decide +kernel
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
