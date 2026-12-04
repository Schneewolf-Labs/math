import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c2436M : Machine 4 := unpackMachine4 12403367497
noncomputable def c2436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf10fc40fc0ff00f1c3c03f000c3030ccc33f0
noncomputable def c2436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cc0f0c3cf0f0ff80333008f020f0800f
noncomputable def c2436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2436tl c2436tr
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2436t⟩
theorem c2436tl_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tl.values = true := by
  decide +kernel
theorem c2436tr_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tr.values = true := by
  decide +kernel
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2436tl c2436tr (by decide +kernel) c2436tl_closed c2436tr_closed
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 12406567497
noncomputable def c2437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13fc43fc03c4cf1c3c33f000c3030ccc00fc
noncomputable def c2437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccf00cc00f3c083c20ff8c0f
noncomputable def c2437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2437tl c2437tr
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2437t⟩
theorem c2437tl_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437tl.values = true := by
  decide +kernel
theorem c2437tr_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437tr.values = true := by
  decide +kernel
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2437tl c2437tr (by decide +kernel) c2437tl_closed c2437tr_closed
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 12608167497
noncomputable def c2438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00cc00f03c403003f03c2
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2438t⟩
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438t.values = true := by
  decide +kernel
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 14208175497
noncomputable def c2439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f3f08c030f08ccd330b3c203c70fcc0c703c00c3c3003f30f1
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2439t⟩
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  decide +kernel
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 14272175497
noncomputable def c2440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc3fcf0b0020f08fc2c3c70fc03c703c00c3c3003f0ccd
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2440t⟩
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  decide +kernel
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 14528175497
noncomputable def c2441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f3f08c030f0b00d33373c2c3c70fc03c703c00c3c3003f000d
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2441t⟩
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441t.values = true := by
  decide +kernel
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 14272183497
noncomputable def c2442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d00c40f1c3c40fc00c3c3000f30fc
noncomputable def c2442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcfc2300c3c2c0080c2c30b3c2
noncomputable def c2442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2442tl c2442tr
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2442t⟩
theorem c2442tl_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tl.values = true := by
  decide +kernel
theorem c2442tr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tr.values = true := by
  decide +kernel
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2442tl c2442tr (by decide +kernel) c2442tl_closed c2442tr_closed
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 14083391497
noncomputable def c2443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c3f0f0b3c23f080f1c3c40fc00c3c30c3f0ccd
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2443t⟩
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443t.values = true := by
  decide +kernel
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 14089791497
noncomputable def c2444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300e30ff3c200083c23f080f1c3c40fc00c3c30c3f0ccd
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2444t⟩
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  decide +kernel
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 14099391497
noncomputable def c2445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e30fcccd0f0800e03f00f100c0c30f0c00cd
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2445t⟩
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445t.values = true := by
  decide +kernel
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 14105791497
noncomputable def c2446tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x16f84d9aba05be13bcee816f86af3ba05be00bcee80cf8334cba05be0cd32e816f832f3ba033e179b2e80cf80000ba05be00002e816f5800018000000000600cf58000180000c000de516f85e6cba0
noncomputable def c2446tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xcf5cd977cc33d6005df316f580177cc5bd7a66aec16f5cd9abb00029366aec000a699abb05bd7abceec16f5cef3bb000293bceec16f5b2f3bb05bd60bceec000a02f3bb00028cbceec000a6af3bb0
noncomputable def c2446tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1578511215520) c2446tlll c2446tllr
noncomputable def c2446tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1eb78003c2d0000000ca040678003c2d33d6cd32fa0cf5de6cbe85bd779b2fa16f5b34cbe833d6cd5df316f5de777cc000ccd5df300035e777cc33d7a65df316f5e9977cc33d779ddf316f5b3577cc
noncomputable def c2446tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7adecd5e7040005e779d17adfa65e705eb7cd979c1019fa65e705eb7de779c17ade005e705eb7b357c2d019e005e705eb7e997c2d7adf365f0b4067e997c2d7adf79df0b4067cd979c1
noncomputable def c2446tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27864431661) c2446tlrl c2446tlrr
noncomputable def c2446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1577810753484) c2446tll c2446tlr
noncomputable def c2446trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x332f363e33d60bcd8f96f582f363e7adecd334b9eb7de6cd2e019ecd334b800302f363e0000cd328696fc000040e000179b28680006af330200000194c080004ef330233f00001038067de6cd2e
noncomputable def c2446trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5bf179b1178cfc334c45e5bd7a6698f8003699a63e33d7a6698f8cfc5e6c45e33d736698f96f5eaf363e000d36698f96f5cef363e5bd6cbcd8f8cf5cef363e33d7abcd8f96f5cd9a63e
noncomputable def c2446trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890588051006) c2446trll c2446trlr
noncomputable def c2446trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x67800058f7adf79a2189eb7b348862019fa622188067cd888627adf3622189eb7e988862019e00221896fc4d9a45e5bf1a6691796fc4ef345e5bf00bcd1796fc32f345e5bf1abcd179eb78008862
noncomputable def c2446trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19fa66977deb7e99a5df019f366977c067eaf35df7adfabcd77deb7cd9a5df019f3bcd77c067b2f35df7adecbcd77c06782f35df7adf79b177deb7b34c5df7ade0bcd77deb7cef35df
noncomputable def c2446trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110842209759) c2446trrl c2446trrr
noncomputable def c2446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1579528012894) c2446trl c2446trr
noncomputable def c2446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53836241) c2446tl c2446tr
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1a66a6cd3357bcefa65e6cb8017d5e73bcd97982f3669979b00018000), (unpackWindows 6 3 5 0x1eb780cf5bd667ac0030000), c2446t⟩
theorem c2446tlll_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlll.values = true := by
  decide +kernel
theorem c2446tllr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tllr.values = true := by
  decide +kernel
theorem c2446tll_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1578511215520) c2446tlll c2446tllr (by decide +kernel) c2446tlll_closed c2446tllr_closed
theorem c2446tlrl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlrl.values = true := by
  decide +kernel
theorem c2446tlrr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlrr.values = true := by
  decide +kernel
theorem c2446tlr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27864431661) c2446tlrl c2446tlrr (by decide +kernel) c2446tlrl_closed c2446tlrr_closed
theorem c2446tl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1577810753484) c2446tll c2446tlr (by decide +kernel) c2446tll_closed c2446tlr_closed
theorem c2446trll_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trll.values = true := by
  decide +kernel
theorem c2446trlr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trlr.values = true := by
  decide +kernel
theorem c2446trl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890588051006) c2446trll c2446trlr (by decide +kernel) c2446trll_closed c2446trlr_closed
theorem c2446trrl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trrl.values = true := by
  decide +kernel
theorem c2446trrr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trrr.values = true := by
  decide +kernel
theorem c2446trr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110842209759) c2446trrl c2446trrr (by decide +kernel) c2446trrl_closed c2446trrr_closed
theorem c2446tr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1579528012894) c2446trl c2446trr (by decide +kernel) c2446trl_closed c2446trr_closed
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53836241) c2446tl c2446tr (by decide +kernel) c2446tl_closed c2446tr_closed
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 14115391497
noncomputable def c2447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc03ec0fb3c233343c23f080cd03c70f103f003030c3c30c3f30cd
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2447t⟩
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  decide +kernel
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 14118591497
noncomputable def c2448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f1c3c70fc00c3c3003f0c31
noncomputable def c2448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fec3f8fc2c0083c2cf0b03e
noncomputable def c2448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2448tl c2448tr
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2448t⟩
theorem c2448tl_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tl.values = true := by
  decide +kernel
theorem c2448tr_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tr.values = true := by
  decide +kernel
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2448tl c2448tr (by decide +kernel) c2448tl_closed c2448tr_closed
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 14121791497
noncomputable def c2449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f008ccd33c7cf1f3370fc03c7c3000c303003f30f1
noncomputable def c2449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff8c3f0ffb3fe3ffbc3e33fbfc2cf08fc2c0fbcfe
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2449t⟩
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tl.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tr.values = true := by
  decide +kernel
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 14131391497
noncomputable def c2450tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x9e5009bda219717ef689677f1b58259c9c6d605e17f1b582194026f680062718d4001b18d73c18d00975225440003000000000c00d2c00030000600334517849c6d60
noncomputable def c2450tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x67dda97465f1b6885865003691463400d22d00625d50d679400da45000003140578717e5c4967c5f97117840265c4197c5f7680019fc63a8967009971000318cf19
noncomputable def c2450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 170038652776) c2450tll c2450tlr
noncomputable def c2450trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x5e82717eda569fc5fb61aac5fc5da56800090e194009c5da5689c5fb60008cf180a7971b5a9d0000c5180a59dfbd89596726f6255785fbd895865c6d6a74d4800090e
noncomputable def c2450trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x65c9c618f1977f1863e195fc677f8652719dfe7949c677f9e57f19dfc634000b0f865000449e16317f1be858009c6fa7600271be9d8c5fc6fa794001127
noncomputable def c2450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 101501919158) c2450trl c2450trr
noncomputable def c2450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 101009053845) c2450tl c2450tr
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0x7f1271c63c5f009003000), (unpackWindows 8 2 6 0x9679e58655e119718d006000), c2450t⟩
theorem c2450tll_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tll.values = true := by
  decide +kernel
theorem c2450tlr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tlr.values = true := by
  decide +kernel
theorem c2450tl_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 170038652776) c2450tll c2450tlr (by decide +kernel) c2450tll_closed c2450tlr_closed
theorem c2450trl_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450trl.values = true := by
  decide +kernel
theorem c2450trr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450trr.values = true := by
  decide +kernel
theorem c2450tr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 101501919158) c2450trl c2450trr (by decide +kernel) c2450trl_closed c2450trr_closed
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 101009053845) c2450tl c2450tr (by decide +kernel) c2450tl_closed c2450tr_closed
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 14134591497
noncomputable def c2451tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2efbd6357c4000c98b5f30cfba6357c4bbee98d5f10cfbd6357c4000c000de50cfb80097c400000000600cf58000180bbee0000602efb80097c4
noncomputable def c2451tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6780098e17dde0026385f77a62dc5d019f58b7175f77d62dc5d019e000f0b5f778003c5d0000000ca04000262d999000158b6664067a62dc5d
noncomputable def c2451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 895670220) c2451tll c2451tlr
noncomputable def c2451trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcfc46b1ab6bbf11ac6adaefc000048e33f004c6adaefc0131ab600000194c0800045b33027dde98d6384067d6358e17ddf58d6384cfc000048e
noncomputable def c2451trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f778131bd77ddf1ac6f5df778000ba7019e04c6edc067c6b1bb733ef1ac5afaefbc6b16be33ee04c5afaefb81316be000d1ac5af8067800058f
noncomputable def c2451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 806557374) c2451trl c2451trr
noncomputable def c2451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27823134945) c2451tl c2451tr
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x56354c6b1ac4098d62d4c5a00240018000), (unpackWindows 6 3 5 0x2efb99f77dde033c0030000), c2451t⟩
theorem c2451tll_closed : every (GhostNGram.checkLocal c2451M c2451S 2) c2451tll.values = true := by
  decide +kernel
theorem c2451tlr_closed : every (GhostNGram.checkLocal c2451M c2451S 2) c2451tlr.values = true := by
  decide +kernel
theorem c2451tl_closed : every (GhostNGram.checkLocal c2451M c2451S 2) c2451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 895670220) c2451tll c2451tlr (by decide +kernel) c2451tll_closed c2451tlr_closed
theorem c2451trl_closed : every (GhostNGram.checkLocal c2451M c2451S 2) c2451trl.values = true := by
  decide +kernel
theorem c2451trr_closed : every (GhostNGram.checkLocal c2451M c2451S 2) c2451trr.values = true := by
  decide +kernel
theorem c2451tr_closed : every (GhostNGram.checkLocal c2451M c2451S 2) c2451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 806557374) c2451trl c2451trr (by decide +kernel) c2451trl_closed c2451trr_closed
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 2) c2451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27823134945) c2451tl c2451tr (by decide +kernel) c2451tl_closed c2451tr_closed
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 14080199497
noncomputable def c2452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc03fc0ff3c233343c23f080cd03c70f103f003030c3c30c3f30cd
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2452t⟩
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452t.values = true := by
  decide +kernel
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 14208215497
noncomputable def c2453tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c40cfc003c40f3c3f3c0033c003f0f33000cc033300f0c000300c0c0f0303f0c0f0f0
noncomputable def c2453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfc303f0f0fc3cc300f0830c30cf0c3ccd03334cccd30334cc0d30c3400cd0c33433cd
noncomputable def c2453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2453tl c2453tr
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c2453t⟩
theorem c2453tl_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453tl.values = true := by
  decide +kernel
theorem c2453tr_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453tr.values = true := by
  decide +kernel
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2453tl c2453tr (by decide +kernel) c2453tl_closed c2453tr_closed
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
