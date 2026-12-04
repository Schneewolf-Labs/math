import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part180
noncomputable def c71M : Machine 4 := unpackMachine4 886621497
noncomputable def c71tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2d64b5ba380b59396e8e00164e5ba2e0059016e8b80164b5ba2e0b59016e8e00164e5ae2e0059016b8b80164b5ae2e00590000bac00000000602e9300001800164002e2e00592dcb8b8
noncomputable def c71tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xae5c6b24002add1ac9000a05c6b24b2b816ec25000aec32b24002ad71ac90000b739c540002d6e7150000e5b9c5400039ce281000005b8a040002dce2810000002dc565748003a99
noncomputable def c71tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c71tll c71tlr
noncomputable def c71trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa002e4e8002816e93aba6a000163a5748000302000a000163805aadd8932000ae5b9d54002adcb755016ab72dd54002ad6b75595d2002dd54002816b755000ae5add540592dd865d
noncomputable def c71trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2d6ae5b9718b2b80004832d6ab5b9718b5a816e5c6016ab5b971805ab96e5c6016ab72d71805aad6b5c6016ae5ad71805a800b5c6000ae5ba4e8002adce93a016a05ad71805a816e5c6
noncomputable def c71tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 718727482) c71trl c71trr
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24341453513) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb7616e7396e5adc05b96e5b96b5ad605ac0058000), (unpackWindows 6 3 5 0xb2b80b501652ba40028000), c71t⟩
theorem c71tll_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tll.values = true := by
  decide +kernel
theorem c71tlr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlr.values = true := by
  decide +kernel
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c71tll c71tlr (by decide +kernel) c71tll_closed c71tlr_closed
theorem c71trl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trl.values = true := by
  decide +kernel
theorem c71trr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trr.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 718727482) c71trl c71trr (by decide +kernel) c71trl_closed c71trr_closed
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 2) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24341453513) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 950621497
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3330f8c3333080cdc337cc203c4f31fcc433100c303cccc70f1
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 1142621497
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f8c3333080cdc337cc203c4f31fcc433100c303cccc70f1
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 1206621497
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3400f10cfc43ff1300f00c31000c0c3f033fc00331
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0ccf0fe3cff8fffe0c308303e0cf343fcd0fc08c0fe
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 438621597
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3330cc3e0334cc23cfb33c0cc703c00c03300cf00f1
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 1078621597
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1cff033103c70fc00c03f0c0f03fc
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33ff8cf30fccc3e0f34cc23f08cfe
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 1335101217
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ec03ccc203370cdf30bf3103c733100c03313cc70f1
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 2679101217
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc3ec00ccc2c334c02f30b0f1fcc40f1ccc403000c43313cc40cd
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 3319101217
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c3000c7331
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc3ec0cccc203370cd300bcc2
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 3959101217
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f30f8003330b0cd000bcc2c3c7f3103c733100c03313cc40cd
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 4599101217
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc3e00cccc2c334002f30b0f1fcc40f1ccc403030c03313cc40cd
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 5239101217
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00ff30b0cd3308c3ec3c7f3103c733100c03313cc40cd
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 5879101217
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f30f803333080cdc337cc203c4f31fcc433100c0c30ccc70f1
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 7735101217
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccc230f80f100c0c300cc40cd
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 9079101217
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c31f0c7331
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc3ec00ccc203370cdf00bcc2
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 9719101217
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc7c3100c0c3030c4331
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc3ec0cccc203370cdf00bcc2
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 10359101217
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc3ec00ccc2300bc02f3080cd03c70f13cc40300cc7331fcc70cd
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 10999101217
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7f3103c733100c0c300cc4f31
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc3ec0cccc2c334c02f00bcc2
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 14135101217
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fb03f33080cdc337cc203c4f31fcc433100c0c30ccc70f1
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 15479101217
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc3ec00ccc2c337c02f30b0f1fcc40f1ccc403030c43313cc40cd
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 16119101217
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c3030c7331
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3ec0cccc203370cdf00bcc2
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 16759101217
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f30fb003330b0cd300bcc2c3c7f3103c733100c03313cc40cd
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 17399101217
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc3ec0cccc2c334c02f30b0f1fcc40f1ccc403030c03313cc40cd
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 20535101217
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffcc3e3308fc2c0fc0f10334ff000c0cf00cc43cd
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 23095101217
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f3308c3e03c40300cc40cd
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 119421297
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc230f80030cc40f100c000c0c300cd
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 759421297
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313c30331ccc430c00c0c30303330c
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330fb03303cccc2c3c40cdc337cc2
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 119421497
noncomputable def c98tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xda392e8a803680002e900da012e8a8036894ba2a00003952694000000006029730000180000004c9a5000025d2694
noncomputable def c98tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ada25c98b80368e4a62e1ada39298b8036897262e00da25298b86b6800262e00da01298b86b6804a62e1ada25298b8
noncomputable def c98tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58518968504) c98tlll c98tllr
noncomputable def c98tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6a52e5356d2e000f26400025ca535000094b94d4000012e2810000000ca04000394a28100009728a040000009715
noncomputable def c98tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xda012e55d001ae4c73440d6b931cd1001a9747344006a531cd1001a972b3440068131cd1035a04c73440d6a531cd1
noncomputable def c98tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59958581) c98tlrl c98tlrr
noncomputable def c98tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1784489700) c98tll c98tlr
noncomputable def c98trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x297c800048e035ae4a5d94006a5c9765000a00012380d6a529765001a04a5d940d68129765001a94a5d94006b929765
noncomputable def c98trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1adc80094c60372e4ba4a8002800993a037200253180dca52e92a000a04ba4a80dc812e92a000a94ba4a8002b92e92a
noncomputable def c98trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 710715690) c98trll c98trlr
noncomputable def c98trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xdca52e4c603729725319adca5c94c6037204b93180dcb9294c66b7204a53180dca5294c66b7294a5319adcb9294c6
noncomputable def c98trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd6b92ea4b001a94ba92c0d6a52ea4b001ae4ba92c006812ea4b6d2e0000c0c0068009a4b001a972a92c0d6812ea4b
noncomputable def c98trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59249976518) c98trrl c98trrr
noncomputable def c98tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59191235782) c98trl c98trr
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1875692787557) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1c97252e025c97292e4b9294a5204a40048000), (unpackWindows 5 3 5 0x3697036806b40068000), c98t⟩
theorem c98tlll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlll.values = true := by
  decide +kernel
theorem c98tllr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tllr.values = true := by
  decide +kernel
theorem c98tll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58518968504) c98tlll c98tllr (by decide +kernel) c98tlll_closed c98tllr_closed
theorem c98tlrl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlrl.values = true := by
  decide +kernel
theorem c98tlrr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlrr.values = true := by
  decide +kernel
theorem c98tlr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59958581) c98tlrl c98tlrr (by decide +kernel) c98tlrl_closed c98tlrr_closed
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1784489700) c98tll c98tlr (by decide +kernel) c98tll_closed c98tlr_closed
theorem c98trll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trll.values = true := by
  decide +kernel
theorem c98trlr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trlr.values = true := by
  decide +kernel
theorem c98trl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 710715690) c98trll c98trlr (by decide +kernel) c98trll_closed c98trlr_closed
theorem c98trrl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trrl.values = true := by
  decide +kernel
theorem c98trrr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trrr.values = true := by
  decide +kernel
theorem c98trr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59249976518) c98trrl c98trrr (by decide +kernel) c98trrl_closed c98trrr_closed
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59191235782) c98trl c98trr (by decide +kernel) c98trl_closed c98trr_closed
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1875692787557) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 759421497
noncomputable def c99tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x36b85463800da8000ba4036a3c2a3800002b1269400000000602b738000180000004c9a500004712694
noncomputable def c99tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x185614d400000097156d6e000f074000470a281036b18c638000000032810000ac28a04000012e281
noncomputable def c99tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58697390304) c99tll c99tlr
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1b18e2b2c006e158acb001aa8e2b2db5b8000383000b18e24a8002800993a001a0026b2c002e15892a036a01e1574002800048e001aa8c71540004638535001a3c2b154006e151c55001b18c7154002aa3892a
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44270901) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x118e151c615800f118c5518e1511e1400240018000), (unpackWindows 4 3 5 0x6d6e06d40068000), c99t⟩
theorem c99tll_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tll.values = true := by
  decide +kernel
theorem c99tlr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tlr.values = true := by
  decide +kernel
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58697390304) c99tll c99tlr (by decide +kernel) c99tll_closed c99tlr_closed
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44270901) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 120221297
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fb00333c80cdc337cf203c4f31fcc433100c3c0cccc70f1
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 184221297
noncomputable def c101tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9b6638c6340059ba318d0016747463426d9d1d18d0016638c6340059c68e8d0016601c63400598000b2c000000006010538000180b666000e3426d980718d0
noncomputable def c101tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe8d1c5400046347150000002dc56764007471500014751c54000016e2810000ea38a067640000281016718c63426d9c6318d00000000ca04000468e281
noncomputable def c101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2669785848016) c101tll c101tlr
noncomputable def c101trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2cdb18c6934059c68e6d9000ae8c6934b36ba31a4d000b18c6934002d1d1a4d000a38c6934002c68ea4d2cec3a3b284059c6347359db201c6934b368e31a4d
noncomputable def c101trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2cdb18d26e8b3b0000403000ae8d26e8b36ba349ba000b18d26e8002d1d49ba000a38d26e8002800b9bab20a0000e08002800058e9db201d26e8b368e349ba
noncomputable def c101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771766830949) c101trl c101trr
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3058687818269) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x231a3a341c69475003a4631746238c68e880718d1c002c0018000), (unpackWindows 8 3 5 0x9db259d8059966d9d9164140028000), c101t⟩
theorem c101tll_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tll.values = true := by
  decide +kernel
theorem c101tlr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tlr.values = true := by
  decide +kernel
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2669785848016) c101tll c101tlr (by decide +kernel) c101tll_closed c101tlr_closed
theorem c101trl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trl.values = true := by
  decide +kernel
theorem c101trr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trr.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771766830949) c101trl c101trr (by decide +kernel) c101trl_closed c101trr_closed
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3058687818269) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 248221297
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fcf230f803203370cd33c80f13cc7f310cc403030c3c0cccc70f1
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 312221297
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300330f800333c80cdc337cf203c4f31fcc433100c3c0cccc70f1
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 440221297
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc340c3100cc400f13cfc0fff0000c0f0303c3c0f00c
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0030fcc830f20c0f83fcd0033430cd0cf343332
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 504221297
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1264985400031f26150000f930a04000012c2810000c930a0400000096150162f7bdf20058c98f7c80162c7bdf200588000a24000000006022bb800018001623931f200000003281
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaf7ca2c8b1a0000303000b264a2c8b158000b9a000a00262c8002b1f28b22c56000e574002bdef94501620019744002c98f945016201c98b40028e4c945000ac7be514002800048e
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64955925) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf7c98f9499200e4f7bd8f7c98f1c9800240018000), (unpackWindows 4 3 5 0x16258ac0028000), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64955925) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 568221297
noncomputable def c106tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3c0f3f0fc3c3ff303c3c0fcf0fccc3fc303ccc3f030000c0f0303f0c0ff30
noncomputable def c106tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc340f0d030340331003c4030d000c4f30c3fc30f00c3ffc3fff03f0300c31
noncomputable def c106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c106tll c106tlr
noncomputable def c106trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c833323c0c8ffcd0c0c83c323cf34fccd0cf34f0cd0033430cd0f3343fcd
noncomputable def c106trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f0fcfc3f030fc303f3c0fccc3f000c303e0f0f830f20fcc8ff320f3cbcc03
noncomputable def c106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c106trl c106trr
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c106t⟩
theorem c106tll_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tll.values = true := by
  decide +kernel
theorem c106tlr_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tlr.values = true := by
  decide +kernel
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c106tll c106tlr (by decide +kernel) c106tll_closed c106tlr_closed
theorem c106trl_closed : every (GhostNGram.checkLocal c106M c106S 2) c106trl.values = true := by
  decide +kernel
theorem c106trr_closed : every (GhostNGram.checkLocal c106M c106S 2) c106trr.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c106trl c106trr (by decide +kernel) c106trl_closed c106trr_closed
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 2) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 760221297
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f3c8c3ec3370f10334cf2fcc73313cc7c0c00c0c300cc40f1
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 824221297
noncomputable def c108tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x59d1d18d00166e8c63426d9d2348b801663a3a340059c68e8d09b6601d22e26d9ba348b800000000601253800018001660002cb26d9c6348b8
noncomputable def c108tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2764807471500014751c540003a8e28100011a38a04000000b7159d920000a040000003281016748c63400598e918d001671a46340000016e281
noncomputable def c108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24098576592) c108tll c108tlr
noncomputable def c108trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb368e91a4d2cdb1a46934002ba31a4d000b18c6934002d231a4d016748d1cd4002c68ea4d000118d1c56c928003a1d2cec3a3b094002d1d1a4d
noncomputable def c108trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2cec000120c002d2349ba2cda3a3a788b36c68e9e2000b47526e8002ba349bab24a0000e08002800058e000a002e6e8002c6349ba
noncomputable def c108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24110794457) c108trl c108trr
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61032213) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xa46918d1d1a51d400e91a44748d2318c62e8c68e8c68e1d1c002c0018000), (unpackWindows 7 3 5 0x59d8059966d9d9364940028000), c108t⟩
theorem c108tll_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tll.values = true := by
  decide +kernel
theorem c108tlr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tlr.values = true := by
  decide +kernel
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24098576592) c108tll c108tlr (by decide +kernel) c108tll_closed c108tlr_closed
theorem c108trl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108trl.values = true := by
  decide +kernel
theorem c108trr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108trr.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24110794457) c108trl c108trr (by decide +kernel) c108trl_closed c108trr_closed
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61032213) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 888221297
noncomputable def c109tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59ba318d0016601c6340059d1d18d0016638c63426d980038d000000000602c93800018001660002cb0059c68e8d0
noncomputable def c109tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x118d1c5400051d47150000e8d1c54000468e2810000000ca04000016e2810000ea38a04000000b715
noncomputable def c109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24098576592) c109tll c109tlr
noncomputable def c109trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x598e986d9000a38c6934002ba31a4d000b18c6934b368071a4d2cec01d30940598e34735000b1a3a934002d1d1a4d
noncomputable def c109trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2cec000120c002c6349ba2cda01d27880028e349ba000a0001638002800b9ba000b47526e8002ba349ba
noncomputable def c109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2707037356930) c109trl c109trr
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2707037370909) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x231a3a341c69475003a4631746238c68e880718d1c002c0018000), (unpackWindows 6 3 5 0xb3b00b32cdb3b240028000), c109t⟩
theorem c109tll_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tll.values = true := by
  decide +kernel
theorem c109tlr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tlr.values = true := by
  decide +kernel
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24098576592) c109tll c109tlr (by decide +kernel) c109tll_closed c109tlr_closed
theorem c109trl_closed : every (GhostNGram.checkLocal c109M c109S 2) c109trl.values = true := by
  decide +kernel
theorem c109trr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109trr.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2707037356930) c109trl c109trr (by decide +kernel) c109trl_closed c109trr_closed
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 2) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2707037370909) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 952221297
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330cfcf2c334cf230fb0f1fcc40f1ccc4030f0303313cc40cd
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 1080221297
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00cc30f20c0f83fcd0033433cd0fcc800f1030c403313ffc000303c3c0f3f03c0300f0d
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 2) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 1144221297
noncomputable def c112tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc3000313f030fff03c030f30c3f3c0ff303c3c0fc30000c0f0303ccc0f3f0
noncomputable def c112tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc334f0cd0fc34330d03c3400cd03034f3f13ffc4f0f100cc400f13f3c4030d
noncomputable def c112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c112tll c112tlr
noncomputable def c112trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f83c3e0f3c83f320c3c8303e0f0c8ffcd0c0c8f3cd3f33433cd0ff343332
noncomputable def c112trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fcfcff3f03cfc333f3ccfccf3f00cff3feffffbf0fefccfbff3eff3fbcc33
noncomputable def c112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261182) c112trl c112trr
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c112t⟩
theorem c112tll_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tll.values = true := by
  decide +kernel
theorem c112tlr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tlr.values = true := by
  decide +kernel
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c112tll c112tlr (by decide +kernel) c112tll_closed c112tlr_closed
theorem c112trl_closed : every (GhostNGram.checkLocal c112M c112S 2) c112trl.values = true := by
  decide +kernel
theorem c112trr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112trr.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261182) c112trl c112trr (by decide +kernel) c112trl_closed c112trr_closed
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 2) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 1208221297
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333cbcf230f80f100c3c0c0cc40cd
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 120221497
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc54985400029f26150000f930a04000012c2810000a930a0400000096150162f7bdf20058b14f7c80162a7bdf200588000aa400000000602353000018001629629f200000003281
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaf7ca2c8b1a8000303000ac54a2ca35b800048e000a00262c8002a9f28b22c6a0025974002bdef945016204b1554002b14f9452c6a000ee64002a58a945000aa7be514002800048e
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64955925) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1ef929f262a4f7bd4f7b14f025896280048000), (unpackWindows 4 3 5 0x2c6a02c40028000), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64955925) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 184221497
noncomputable def c115tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59b2318d0016601c6340059b9918d0016638c6342f9980038d000000000601053800018001660002eb0059d1cc8d0
noncomputable def c115tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32347150000002dc5677400747150000e651c54000328e2819dd00000a040000003281000005b8a04000468e281
noncomputable def c115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24098576592) c115tll c115tlr
noncomputable def c115trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59c68e65d000a38c6934002b231a4d000b18c693677c8071a4dba0a000e874b3b8e8eca1000b4732934002b991a4d
noncomputable def c115trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb3b8000403000a38d26e8002b2349ba000b18d26ea77c80749baba0a0000e08002800058e000a002e6e8002b9949ba
noncomputable def c115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771901048677) c115trl c115trr
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73615125) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x118d191a0e34732801d2318b2311c62e644038c68ea398002c0018000), (unpackWindows 7 3 5 0x13be4b3b80b39dd174140028000), c115t⟩
theorem c115tll_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tll.values = true := by
  decide +kernel
theorem c115tlr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tlr.values = true := by
  decide +kernel
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24098576592) c115tll c115tlr (by decide +kernel) c115tll_closed c115tlr_closed
theorem c115trl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115trl.values = true := by
  decide +kernel
theorem c115trr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115trr.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771901048677) c115trl c115trr (by decide +kernel) c115trl_closed c115trr_closed
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 2) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73615125) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 248221497
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fcf230fb03203370cd33c80f13cc7f310cc403030c3c3cccc70f1
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 312221497
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00c003c00fcf2c334cf230fb0f1fcc40f1ccc4030f0f03313cc40cd
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 440221497
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030334cf230f833100c0c3cf0f00f1
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 504221497
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x34300d030c40331003c4fff03c0f0f0f0000c0f0303cfc00031
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fbf0030ccc83f320c3c833cd0ff3400cd00c340f0d0c3343032
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 2) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 568221497
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c340331003c4030d3ffc0f03c000c0f0f03cfc00c31
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0030c3c8303e3c0f833320c33433cd0ff343f32
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 2) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 760221497
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9615000165498540002a4c2810000000ca04000012c2810000f930a04058d94f7c80162a7bdf200588000aa400000000602353800018001623b29f20058bdef7c8
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2bdf28b22c6a0000e0c002d9528b2000a000123800280098b2000aa7ca2c8002a9ef945000af7be5140028eca9450000f7c9854b1a8003b1d000b653e5140588076555
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 43984405) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1d9ef929f2b2a4f7bd4f7d94f1d9400240018000), (unpackWindows 4 3 5 0x2c6a02c40028000), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 2) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 43984405) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 824221497
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x61947150000002dc5677480747150000ca38a040000003281000005b8a04000468e281016718c6340059e1918d00166c8c63400598000bac0000000060125380001800166ec323427748000281
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb3b8000483000ac8d26e8002c6349ba000a002e6eae928000382000a0001638002e1949ba000b18c6934002e191a4d000ac8c6934b3b8e8ec25000118d1c56e928003a1d000aec32934059d1d865d
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52643605) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x51d88c68c8d30ca00748c62c8c70c88e8e7618002c0018000), (unpackWindows 6 3 5 0xb3b80b39dd374940028000), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 2) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52643605) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 888221497
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x18651c54000323471500011a38a04000016e2810000ca38a04000000b715016718c6340059e1918d00166c8c63400598000bac00000000602e93800018001674c323400000003281
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb18d26e8b3b8000483000b86526e8002800058e000a002e6e8002b2349ba01663a61974002b231a4d000b18c6934002d30ca4d9dd2000e874b3b8074c25000b86469367748000382
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73615125) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1d3118d191a619400e918c5918e191a618002c0018000), (unpackWindows 5 3 5 0x167701673ba40028000), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73615125) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 952221497
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccf230f80f100c3c3c0cc40cd
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 1144221497
noncomputable def c125tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03c3f0f0fcf03cfc0fff03ccc0ff30000c0f0303f0c0f0f0
noncomputable def c125tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0d00334030d0cc340f0d00cc400f13fcf00031030c40c0d
noncomputable def c125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c125tll c125tlr
noncomputable def c125trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33320fcc8ffcd0c0c83c320cf34f3cd3c3343ccd3f3343fcd
noncomputable def c125trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fffcfff33fc3cffcf3fc0cffc330f3c8303e0f0fbf333
noncomputable def c125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c125trl c125trr
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c125t⟩
theorem c125tll_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tll.values = true := by
  decide +kernel
theorem c125tlr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tlr.values = true := by
  decide +kernel
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c125tll c125tlr (by decide +kernel) c125tll_closed c125tlr_closed
theorem c125trl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125trl.values = true := by
  decide +kernel
theorem c125trr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125trr.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c125trl c125trr (by decide +kernel) c125trl_closed c125trr_closed
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 1208221497
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0cc303e3c3f83f320cf343fcd0c3c80f0d00cc400f13c0f000303cfc0fff0030c400cd
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 1400701217
noncomputable def c127tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3100cc7ccf0f0fc3cff0f0cc3cf30000c3c030f30c3c0f0
noncomputable def c127tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccd3cf343f0d00334f0cd3ffc40c0d3c3c4fcf13cfc4330d
noncomputable def c127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c127tll c127tlr
noncomputable def c127trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3efc3f83c3eff0fbf33e0f3c8303e0c0c83c320c3cbf03e
noncomputable def c127trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3cf00f3f03cf30f3f00cf303fcffbfffe3c00cff03
noncomputable def c127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261374) c127trl c127trr
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c127t⟩
theorem c127tll_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tll.values = true := by
  decide +kernel
theorem c127tlr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tlr.values = true := by
  decide +kernel
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c127tll c127tlr (by decide +kernel) c127tll_closed c127tlr_closed
theorem c127trl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127trl.values = true := by
  decide +kernel
theorem c127trr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127trr.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261374) c127trl c127trr (by decide +kernel) c127trl_closed c127trr_closed
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 2) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 1464701217
noncomputable def c128tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb6518540005194615000005b0a04000328c2810000002d854a740000281ec500000a05f1d000018000000000600b1d0000180ec7400006000000003281
noncomputable def c128tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7c64b6518f7b192d9463d7c654651ec7b1951947b12c64b6518f5f192d947b1ec64b651ec7b19000b7b12c64002dec5f19000b7b12c64b651ec4b1951947b1
noncomputable def c128tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2137014668077) c128tlll c128tllr
noncomputable def c128tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaca32916327b28ca452c7a05b2915f1e816ca45ec7a05b2917b19001963d000a05b2914b19001963d7c6546518f7b19519463d7c6400658f6327816ca45
noncomputable def c128tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f19016c7d17c64ca31f464f8832cec98f620cb3b264f88016ec993e2ca33b263d8b28cec97c7aca32917b1eb28ca450162ca33b24058832cec9
noncomputable def c128tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 764154530373) c128tlrl c128tlrr
noncomputable def c128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762710672957) c128tll c128tlr
noncomputable def c128trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8f62002d9f4e8280003828f6346519d4058800b67d93e2002d9f63d8ad94675016346519d4058ad9467593e2000ffa63d88003fe993e2b6519d64f8d194675
noncomputable def c128trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7c7ab6522cbb1ead948b2000ab6522ca327ad948b22c7ab6522ca3278000cae000a002e2c9f1f800058e000a0001638b1f800058eec7e000163a327800b8b2
noncomputable def c128trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2371493036930) c128trll c128trlr
noncomputable def c128trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x414e000100e3d880004038c9e05b234a327b28c8d27c7a0002368b1e80198b27c7a00662c9f1ed1948b28c9f46522c8b1ed1948b2ec7b46522cbb1e80198b2
noncomputable def c128trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23d8b28c9538f62000359e3d8816c9530162ca3254e4f8b28c95393e346524cc058816c95393e200034be4f8800b93393e2b6524ce4f8816c953
noncomputable def c128trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23756541231) c128trrl c128trrr
noncomputable def c128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 756631730) c128trl c128trr
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23756554217) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x668ca2d94651805b00058000), (unpackWindows 17 3 5 0x763d7c7a58f7b193e322c651ec64f880b18c9fd8a0a7420a78a0a74140028000), c128t⟩
theorem c128tlll_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tlll.values = true := by
  decide +kernel
theorem c128tllr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tllr.values = true := by
  decide +kernel
theorem c128tll_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2137014668077) c128tlll c128tllr (by decide +kernel) c128tlll_closed c128tllr_closed
theorem c128tlrl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tlrl.values = true := by
  decide +kernel
theorem c128tlrr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tlrr.values = true := by
  decide +kernel
theorem c128tlr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 764154530373) c128tlrl c128tlrr (by decide +kernel) c128tlrl_closed c128tlrr_closed
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762710672957) c128tll c128tlr (by decide +kernel) c128tll_closed c128tlr_closed
theorem c128trll_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trll.values = true := by
  decide +kernel
theorem c128trlr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trlr.values = true := by
  decide +kernel
theorem c128trl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2371493036930) c128trll c128trlr (by decide +kernel) c128trll_closed c128trlr_closed
theorem c128trrl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trrl.values = true := by
  decide +kernel
theorem c128trrr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trrr.values = true := by
  decide +kernel
theorem c128trr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23756541231) c128trrl c128trrr (by decide +kernel) c128trrl_closed c128trrr_closed
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 756631730) c128trl c128trr (by decide +kernel) c128trl_closed c128trr_closed
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 2) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23756554217) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part180
