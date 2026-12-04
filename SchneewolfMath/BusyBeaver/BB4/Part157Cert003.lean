import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part157
noncomputable def c390M : Machine 4 := unpackMachine4 1031868977
noncomputable def c390tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x62431404aa1d000005010000000031405d145000005012a875079b40f0514500000501a1d1400001404aa1d01e6d03c00049079b84c0aa1401e6d03c0001508a55ca00000000003000000101890c0000000066d0140006508a55ca0aa1441e6d03c
noncomputable def c390tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0xa1d3db41e99b6874f0007a66da143db41e99b6874f0001a66d00001e6e1652400008a55d265a143c001e99b4aa1441e6cf412a850079b3d04aa1d01e6cf4114aa1e6d07464000540624a0d000022957485452a819b41d192a874019b3d04aa1d41e6cf41
noncomputable def c390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21474839053) c390tll c390tlr
noncomputable def c390trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x64aa1e6d051d8064a6d07a86e14aa1e6d051d8001242294c5e14aa1e6d0894992a879b4225201928001ea1b9d3e600001e1a0052800001808000019b4060200065079b2a1592a819b41d7964aa1e6d075e4001901e6ca8501231b4229a54014a6d01a826
noncomputable def c390trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1929b422968e874f6d079b9b00529b422968c048c6d079b9ba143c001e6e6e874f00079b9ba143db41e6e6c00006d01890348c9866d07a29232679b41e8a50f99e6d079e9d3e600001e7a50f9866d079e9d3e619b41e7a74f99e6d079e8000500019b2b
noncomputable def c390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 356130098257530) c390trl c390trr
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 442725228879225) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x108a56d089b41e00079079b01e6c019b79b4066d040625b406000180000), (unpackWindows 16 3 6 0x64aa052a82a87400192a8500012a1d3e850f01230064a0052a8745745145145000140000), c390t⟩
theorem c390tll_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tll.values = true := by
  decide +kernel
theorem c390tlr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tlr.values = true := by
  decide +kernel
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21474839053) c390tll c390tlr (by decide +kernel) c390tll_closed c390tlr_closed
theorem c390trl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390trl.values = true := by
  decide +kernel
theorem c390trr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390trr.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 356130098257530) c390trl c390trr (by decide +kernel) c390trl_closed c390trr_closed
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 442725228879225) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 1035068977
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c02300080c020000830cd00f3700020c03400f100fc430f0000c000f0003303c0d
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330cc3c330c0cc0033300cc0c3333038c00e03038c30200c0b03020003800ce
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52226) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52226) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 1044668977
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334c0d3c340cd03300f100c0c3003c03f1
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf30e00ccc33003b00e0c0b302c30830e
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 1047868977
noncomputable def c393tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c4ccc00c00f00333ccc
noncomputable def c393tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34c0df0343f1fcc40f1f3c400d
noncomputable def c393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c393tll c393tlr
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccfc333ccc0333c3bf0e30cc30ec30b00e0c08ccd000b002cc0b30e
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c393t⟩
theorem c393tll_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tll.values = true := by
  decide +kernel
theorem c393tlr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tlr.values = true := by
  decide +kernel
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c393tll c393tlr (by decide +kernel) c393tll_closed c393tlr_closed
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 1054268977
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334c0d3c340f100c00f003303f1
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc03330cf00e0c0b302c30b30e
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 1060668977
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2aac69becd556b0003b35b5ac000ecd4002800050d0000000ca040001923281000b0325436d668006d4c2aba69c2a6156680d37c00000034e0500000000180b59a000060000040c9180b59a0002a62d6c80067e8
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa001a6acaab1a706d60001381920d56b00d36beb5ac036b2dad6b00066beb5ac0001b580554e06ea6000069c0c0ad6b000068e01553856dd6d6b0015b3555ac033ed96d6b00cfb6501540000c0956b00dacb6
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1471831694133) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x699a70819338180030000), (unpackWindows 6 3 5 0x2d6b2ad62aac02a80028000), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 2) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1471831694133) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 1063868977
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3b568006d4d57620b4dae55dc82d36b92aba69baa64002800050d000ae3254355da80d36b90000000ca055da82d373457720b4dcd000000d37140000000060000038c918057620b4dcd00001923281
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3b9680169ebec5a005a7afb5680169eb0001371920f2dd0000b5a2abb69bb39800280069ab2abb69ba3580554dc6ea62abb69bb3180001a6e302ee5a005b5340550000302ab740002c6a2dd0000b5a
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4060489018701) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2c0b4c0699a6e719337180030000), (unpackWindows 10 3 5 0xaaeabb9576aaec7b96f6adec5a02a80028000), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4060489018701) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 1076668977
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f34f0d0fc4c0d3334ff00330cf000c00f00fc00f1
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc333ccf3fec3f83fe00cf03eccfb0c20c0b302cf080fe
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 1079868977
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdfc340cdf0343f13034f0d33c7ccc03c40cc00c00f03333cf1
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33f0ccf3300ccf3efcf8c330cf803ec0fb302c008302c30b33e
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 1086268977
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0083023c34ccd3f340f10fc40cc00c00f00f30c0d
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc03330ccf33ccfb0fec30b3c2c0fb3fe
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 1028668997
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f130fc400f103330cccc303c70cf00033300f0000c30030033c0c0cc
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3333ccccf303330c38303300ccf3ccd3000b30cdcc03430cd0f334c00e
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 1031868997
noncomputable def c401tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x3140400004890c50164a98079b48f052a601e6d27464a98079b49d000196d28d72800051b41b84c000000066d2140000000000c0000006d22430000015b4a35ca052a601e6d23c
noncomputable def c401tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xa99d0001a46d2a63c001e91b4000041b859510000128d75194a98f0001a46d64a98079b750452a60066cf4900015b489283400004a35d41564a98019b750452a601e6cf49
noncomputable def c401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21474839053) c401tll c401tlr
noncomputable def c401trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1432401e6d04a00051b4a33178014a19b4a62600529e6d2989943240066d04a005280000180a63e400001e1a00065b41b2a14050c19b4a48d01431e6d29236676400001e1a
noncomputable def c401trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x14a79b4a39b01929e6d28e6c050c79b41b932a63c001e6e4ca99d00079b930000066d2240c000500019b2b01929e6d099ba63e400001e7a99d90000079e8050c19b41b93
noncomputable def c401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6915328583278) c401trl c401trr
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 186491775460461) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x6d28c001e01e6db41b0066de6d219b49e6d019b41b489000180000), (unpackWindows 11 3 6 0x192a614a98a99d0006400142a63c050c01928014a000140000), c401t⟩
theorem c401tll_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tll.values = true := by
  decide +kernel
theorem c401tlr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tlr.values = true := by
  decide +kernel
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21474839053) c401tll c401tlr (by decide +kernel) c401tll_closed c401tlr_closed
theorem c401trl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401trl.values = true := by
  decide +kernel
theorem c401trr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401trr.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6915328583278) c401trl c401trr (by decide +kernel) c401trl_closed c401trr_closed
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 186491775460461) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 1035068997
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0020000b00020f334300d0c33403cd003c43cf00033030f0000c000f0033c003f1
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccc333300cc0cce000cc303330c38c00e00c3b0cc2c03080cc20003800ce
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 1044668997
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334c0d3c340cd03300f100c0c3003c03f1
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cc38c330ccf00ecc0b0c2003830e
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 1054268997
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cccc330ccf00ecc0b0c2cc38ccd3034f0d03c403003c00cc0fc7002
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 1070268997
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3343ccd003c403f10c0340ccc30f3000cc000c00cf030330cfcc
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfcf3ff30fccf30f3cf3cf303300ccccf3e300f8c33e0c0cc3333
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 1076668997
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f34f0d0fc4c0d3334ff00330cf000c00f00fc00f1
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf330ffb3fe30cf33e03fb3c2cc0b0c2c0fb0fe
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 1086268997
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdc008c0d3c34ccd0f300f100c00f003303f1
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccc330cccf33ccfb0fec30b3c2c0fb3fe
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 1038269037
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1c3f0cfcf3f0c3cf0f00f000c3c30c3c00fc
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cf002c0380333034ccdcfc4ff1ffc7ccd
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 1070269037
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c333034ccdc00b0fc03c4c3c00c3c3003f30f1
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 1025469057
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc008c3303c403003f0c0d
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 1028669077
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f038c33c008c0df034c0e33c7cfc03c40fc00c303033f3cf1
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 1060669077
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf03e30fb002c334ccd00f8c0d03c70f103f003030c3c30c3f00cd
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 1070269077
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cf00230fbc3ef3f00f100c00fc33f0c0d
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 2305469097
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0ccc0fc008c0df034c3333c7cfc03c40fc00c303033f3cf1
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 3585469097
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc33303f002c3c4c0d30cfc31c0c4c3133f003003f30fcf3f00f1
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 4865469097
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0fc008c3303c403003f0c0d
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 8705469097
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f00230cc0f100c003c03f0c0d
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 16385469097
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3fc008c33f0cfc3103c4cfc00c00fcf3f0c0d
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 17665469097
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffc0230ccc0d00c00fc03c7002
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 18945469097
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ff00230cfc33f3f00f100c00fc33f0c0d
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 21505469097
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3fc008c3303c403003f0c0d
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 1038269157
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f100fc433f13cfc400fc000c0c0f0f03c000f1
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cfc00ec00ccc0020c334f0cdfc334c00e
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 1070269157
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f100fc433f13cfc7c0fc000c000fc303f000f1
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cfc03e0c0ccc0020c334f0cdfc334c03e
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 1031869177
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000143594980002810000000ca040001923281294a0000a066528000281000000006000003cc918000000345e529328000281
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x280068ab0155179a89a9360006a460001179920c05500003029b280002664aaa1a2f999552603458f40001a2f302
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 734827789) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x689a2f799317980030000), (unpackWindows 11 3 5 0x13650aaa3293552749b00555265994a52940028000), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 2) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 734827789) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 1035069177
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xb00020f334300d0c33403cd003c43cf0003f030f0000c000f0033c003f1
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3333cccc0330333800330c0cc0f0e33c38000e00f0b03c23003800ce
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 2) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 1044669177
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0080cd3034f0d33340fc03c4f3000c0c3003c03f1
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf33c33b3ce30cf00e0c3b3c2c3083c2003b30e
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 1047869177
noncomputable def c427tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc7c310cc4f3133f3cfc00c00f003f0c31
noncomputable def c427tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0d3fc7ff133c7cf10fc4c0d
noncomputable def c427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c427tll c427tlr
noncomputable def c427trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03b0c20f0b3c2c00b302f334fcdff340c2
noncomputable def c427trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfc330cccf333f3bfcec3383cecf38c33
noncomputable def c427tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c427trl c427trr
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c427t⟩
theorem c427tll_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tll.values = true := by
  decide +kernel
theorem c427tlr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tlr.values = true := by
  decide +kernel
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c427tll c427tlr (by decide +kernel) c427tll_closed c427tlr_closed
theorem c427trl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427trl.values = true := by
  decide +kernel
theorem c427trr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427trr.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c427trl c427trr (by decide +kernel) c427trl_closed c427trr_closed
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 1054269177
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008f0d3334fcd03c43f100c00f003f0c0d
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf3ce30cc333c03b30ec3083c2cf0b0ce
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 1060669177
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800050d559a034df1000000032810000648ca04aad9a71a980000000060000044c91800000034e25156c80d37bc
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x280069ab2aac69c5b58aab1a6fce60001389920c0554e26da6015538d6db40550000302000069c4c08aab1a6fcb6
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 743216397) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x699a71899338980030000), (unpackWindows 4 3 5 0x2aac02a80028000), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 743216397) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 1063869177
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000143595980002810000000ca040001923281294a0000a066528000281000000006000003cc918000000345e52b328000281
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x280068ab0155179aa9ab360006ac60001179920c05500003029b2a0002664aaa9a2f999556603458f40001a2f302
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 734827789) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x689a2f799317980030000), (unpackWindows 11 3 5 0x13654aaab2b3556759b00555665994a52940028000), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 734827789) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 1076669177
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f34f0d0fc4c0d3334ff003f0cf000c00f00fc00f1
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3333ccf3fec3f83fe30cf03eccf83c2cc0b0c2cf080fe
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 1079869177
noncomputable def c432tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f103c4cf1f3c4cfc00c00f003f3cfc
noncomputable def c432tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f34f0dffc4c0df037f0d
noncomputable def c432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c432tll c432tlr
noncomputable def c432trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fec0fb33e03f83c2c00b302c30b3c2
noncomputable def c432trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3333cccc33cff8ffefffbc33
noncomputable def c432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c432trl c432trr
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c432t⟩
theorem c432tll_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tll.values = true := by
  decide +kernel
theorem c432tlr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tlr.values = true := by
  decide +kernel
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c432tll c432tlr (by decide +kernel) c432tll_closed c432tlr_closed
theorem c432trl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432trl.values = true := by
  decide +kernel
theorem c432trr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432trr.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c432trl c432trr (by decide +kernel) c432trl_closed c432trr_closed
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 1086269177
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00b3023c34ccd3f340f10fc40fc00c00f00ff0c0d
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccc330cccf33ccfb0fe0f0b3c2c0fb3fe
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 1028669197
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc4300dc3ff303fc03ff000f1c03f3003c003f00ff0000c033f00ffc003fc
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcccff300fcc3033303ccc3f303f3803ce30f38c00203f343fcd30338cfce
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 2) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 1031869197
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3d23281a4ca0000a0594980002810000000ca04a5280002810000000060000045e918000000345e526528000281
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa001a2ad5460006a46000068bd20c0550000302000b17a54368ca00009992aa803458f40551a2fa26
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089933) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xd1345f17a40030000), (unpackWindows 10 3 5 0x28ca15546526aa300555265994a52940028000), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 2) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089933) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 1035069197
noncomputable def c436tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x31404529201a85d3014a8806a174e0529701a855280000000000c000000651243000000001994450529f01a85528
noncomputable def c436tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x529a85d7e24529f01a84a7500529a85549f4014a6a15525d0001400002834000565124a0d00529a85d5d24529701a84a75
noncomputable def c436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1150338305) c436tll c436tlr
noncomputable def c436trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x48c88000069a972a200001a6a7ca88000069a8529201a84c5688e8800006868014a1994622614a8801993918a88e0001a266
noncomputable def c436trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2a238001a862ca7ca0006a18b29230001a862c00050001992b29f28001a8a18a48c0006a286000006651240ca5ca0006a18b
noncomputable def c436tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 182287002411654) c436trl c436trr
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1417339209218) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x6a1000680199199459449000180000), (unpackWindows 11 3 6 0x52a214a7c529714a48a88e29230a7ca29728014a000140000), c436t⟩
theorem c436tll_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tll.values = true := by
  decide +kernel
theorem c436tlr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tlr.values = true := by
  decide +kernel
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1150338305) c436tll c436tlr (by decide +kernel) c436tll_closed c436tlr_closed
theorem c436trl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436trl.values = true := by
  decide +kernel
theorem c436trr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436trr.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 182287002411654) c436trl c436trr (by decide +kernel) c436trl_closed c436trr_closed
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 2) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1417339209218) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 1044669197
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3334fcd3034f0d03340fc03c4f3000c0c300fc03f1
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc3f3c33b3ce30cf00e0c3b3c2cc0b0c2003b30e
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 1047869197
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800050d000b37a543637a80002810000000ca040003d23281294a0000a06a528000281000000006000004de91800000034de52f528000281
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1a6f483000a001a6ac0550000302015469bf09a3760006c4e2c6e034d8f63788006be1000b37e22a4b1b80d88b1bc6e03622c40589a6fbe1
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237197384345) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xd334df37a40030000), (unpackWindows 10 3 5 0x2f1b96378deb1bc4058dea5a94a52940028000), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 2) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237197384345) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 1054269197
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008f0d3334fcd03c43f100c03f003f0c0d
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf38c333ccf30ec30b3c2c03b0ce
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 1063869197
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cdcc03730cd03fc7f031003c4300dcc0c40ffc33ff000fc000c00ff0303f0f031
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff303fcc3ff30cfcf303300fcf33f333ff8c0fe30ff8c0020ff373fcd300f83033
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 2) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 1076669197
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c43f13034ff000c0cf00fc00fc
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ffb3fe30cc0fe3f37002c0fb0fe
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 1086269197
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343f130343fc00c03f003f00f1
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcf3fec00b03ec3f8c33
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 1115068817
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c00800e00cc0cd00c00f13034002
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 8811068817
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300803e30cc0cd00c00f13037002
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 1147068817
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf330cfb0c200f8c33cc080cdc008c0d00c00f13c340c2
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 1156668837
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c0080ce03c40300030c0d
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 1156668857
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcce30cf0cec0080ce333b0f1f0c40f100c4030003300c30c4c0d
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 1156668877
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc008f0d00080f100c000c0c30c0d
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc330ccc0cecc080c2c308033
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 1156668897
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc23c37002cc080f100c000c0c30c0d
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30cccf3303cc0330f0b3c20338c33
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 1156668937
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c0080ce03c40300030c0d
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 1156668957
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc33333b002033bcce03c4c31f0c700c00c000c00c4c0d
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 1156668977
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cccc330ccc0ce030b0c200cf0023c3400203c4030003030c3037302
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 1156668997
noncomputable def c453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3330cc33303380c2c308033c008c0d3c3430c00c000c03c7302
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c453t⟩
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  decide +kernel
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 1156669037
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf00200380ce03c4c0d00c0c3000f00cd
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 1156669057
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f338c33c33b0020338ccec3c7c3103c703c00c003c30c4c0d
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 1156669097
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c0080ce03c403000f0c0d
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 1156669137
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4c0dcfc70f10fc4ff1c0f3cf000f30f000c00f033c00f1
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cccce033b0cef33bfcdc00b3cdf3343cd3f3700e
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 1156669157
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c0080ce03c403000f0c0d
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 1156669177
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf3303380c2c308c33c008c0d3c3433c00c003c03c7302
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 1156669197
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc08f0dc0080f100c003c0cf0c0d
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3333ccc0cec3083c2cf08c33
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 1159868817
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc008f0d0008c0d00c00f1003430d
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc330ccc0cecc080c2c308033
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 1163068817
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0b0020c08f0d00c00f13034002
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc330ccc0cec30800e0c38033
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 2446268817
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0338c33303403003c7002
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 8846268817
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0338c33303403003c7002
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 15246268817
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc003f000cc000e0033830330030800cd3000800f1000c030300c0340cc2
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 21646268817
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30038c30e30f08c00230308cfc20c33403f10c0340cf0000c000f0003c43ccd
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cff0ff3c33cf03f3000fc33330fccf0033003380cce0c0cf00f3
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 1172668817
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc333ccf302c3080ce3034f0d00c033003c7002
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 1175868817
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00830d3c37f0d33c4c0d00c033103c7c0d
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfc330cccf33333bcce030b0c20338c33
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 1179068817
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf3300cf0c20338c33cc0b0020c08c0d00c00f13c340c2
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 1182268817
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf33c3080ce30cf002cc08c0d00c00f13c340c2
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 1188668837
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f3f8c3303fbc0dc008cfef3c40f133c4c0c00c3030f030c0d
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 1188668857
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcfe30cf0fec0080fe33fb0f1f0c40f1c0c40303033c0c30c4c0d
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 1188668877
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c0080fe03c40303030c0d
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 1188668937
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf00203f80f100c000c3030c0d
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 1188668957
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30023034f0d00080f100c0c0c3c3000d
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc330ccc0fecc080c2c308033
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 1188668977
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf00200f80fe03c4c0d00c0c3030300cd
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 1188669037
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0fec3f803e3337002c0f80cdc3c4c0d30f003030c3c3003c70cd
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 1188669057
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3303f8cfef3f80f13037c3c00c0c3cf0c7002
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 1188669097
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0fe33fbcfe03c4c0d00c0c3cf0f3002
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 1188669137
noncomputable def c480tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0c3cf0f00fccfc0ff000c0c300fc3ff0
noncomputable def c480tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f13ff3ffcf3f03fccff00f1
noncomputable def c480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c480tll c480tlr
noncomputable def c480trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b3cd3f37fcd3337ccd30340cdc3343cd
noncomputable def c480trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ffb3fe30cccfec0f80fec3fbcfe
noncomputable def c480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c480trl c480trr
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c480t⟩
theorem c480tll_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tll.values = true := by
  decide +kernel
theorem c480tlr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tlr.values = true := by
  decide +kernel
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c480tll c480tlr (by decide +kernel) c480tll_closed c480tlr_closed
theorem c480trl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480trl.values = true := by
  decide +kernel
theorem c480trr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480trr.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c480trl c480trr (by decide +kernel) c480trl_closed c480trr_closed
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 1188669157
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf00200f80fe03c4c0d00c0c3030f00cd
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 1188669177
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c0080fe03c403030f0c0d
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 1191868817
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3f8c33303403003c7002
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 2478268817
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0ccc0ff3f80fe33f8c33f037cf130340f100c303033c7002
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 15278268817
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3fc0f80fec3f8c0d33340f100c3c30c3c7002
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 1204668817
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343f13034ff000c0cf00fc00f1
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3fecff80fe3f37002c0fb0fe
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 1207868817
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337ff13037c0df3c43f100c00f133c4ff1
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccfef3f8c33c0f80fe3f37fcdc00b0fe
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 1211068817
noncomputable def c488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf3303f83c2cf08c33030b002cc08c0d00c00f13c370c2
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  decide +kernel
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 1214268817
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30cccf3303f83c2cf08c33030b002cc08c0d00c00f13c370c2
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 2497468837
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfc008c3303c40300030c0d
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 2497468857
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0cf333fc33c008c33033f0f1f0c40f100c4030003300c30c4c0d
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 2497468877
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3033c03330cc0f3303400200c000c03c7002
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 2497468897
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3303cc3f3303700200c000c03c4033
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 2497468937
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfc008c3303c40300030c0d
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 2497468957
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff0cf00230cc0cf03c4c31f0c700c00c000c00c4c0d
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 2497468977
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3033c03330cc0f3303400200c000c03c7002
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 2497469057
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccff0cf00230cc0cfc3c7c3103c703c00c003c30c4c0d
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 2497469077
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3008c33003cc0d00c003c03c7002
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 2497469097
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfc008c3303c403000f0c0d
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 2497469157
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfc008c3303c403000f0c0d
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 2497469177
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc08f0dc0080f100c003c0cf0c0d
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f30fcc333c30b3c230ccf33
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 3777468817
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3033c03330cc0f3303400200c00f10037002
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 5060668817
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0038c33303403003c7002
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 5092668817
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc00803e30ccc0d00c0c3003c40cd
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 8897468817
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33033f302c308c333034f0d00c033003c7002
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 10177468817
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf000800c200c34f30d300083cf10c03400f1000c003310c3c4f00d
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c3ccf00fcc0ff30033c03333cccc30330330bccc23c0cc0cf3
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 2) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 11457468817
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03cc3f330cf3c200ccf33cc0b0020c08c0d00c00f13c370c2
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 15297468837
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30cfc0dc00bc33f3c40f133c4c0c00c3030f030c0d
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 15297468857
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff0ff33ffc33c008c3303ff0f1f0c40f1c0c40303033c0c30c4c0d
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 15297468877
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xffc008c3303c40303030c0d
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 15297468937
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff00230cc0f100c000c3030c0d
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 15297469057
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30cfc3303fc0f13037c3c00c0c3cf0c7002
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 15297469097
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc33f0cc0ff03c4c0d00c0c3cf0f3002
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 16577468817
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30cc0ff303403003c7002
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 17860668817
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ccc0ef03bc33f037cf130340f100c303033c7002
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 17892668817
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3303ff03ec00803e30fb0cd30340cd03c403030c3c30c3c4ccd
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 21703868817
noncomputable def c517tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x292a000e935b4a8003a4d400299ab40d000b16ad034a8b00069350000000ca0400035632810000000060000019ab180000116ac600002800040d
noncomputable def c517tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2549000073a95240736919169000071a01500336cb8054362db2eb4a916c64d4a8b45b1935b4a8e6c64d4a8b39b1935a4a916c64d40540000302
noncomputable def c517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828833331509) c517tll c517tlr
noncomputable def c517trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8b000e6cba4a8e6c5b2c002c5b16a3a4a80039b2ed2a000e6cb0000d8b565c00280066a39524d8b6919169362da460000033565c002b9b16a3
noncomputable def c517trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150d8b636e549362d8d345a4d8b634c05401cd8db2a2d16c5b2e54901cd8d32a2ce6c5b2e92a45b16cbb4a916c5b2d16901cd8d3
noncomputable def c517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3103711237835) c517trl c517trr
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196418718278) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x22d8b9b1001cd8b40e680cd8b5666ac0030000), (unpackWindows 8 3 5 0x2a2d695292a22d2952402a00028000), c517t⟩
theorem c517tll_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tll.values = true := by
  decide +kernel
theorem c517tlr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tlr.values = true := by
  decide +kernel
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828833331509) c517tll c517tlr (by decide +kernel) c517tll_closed c517tlr_closed
theorem c517trl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517trl.values = true := by
  decide +kernel
theorem c517trr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517trr.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3103711237835) c517trl c517trr (by decide +kernel) c517trl_closed c517trr_closed
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 2) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196418718278) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 21707068817
noncomputable def c518tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15003368b8054462da2e000b16ad034054000030245240001c680003563281000a000103400045ab1800000000060000019ab1800000000ca0400299ab40d
noncomputable def c518tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29293a319464524e8c651a92901d19464524074651a5293a3194694a4003a51a929000e9462a28e8c64d8a8a463193694a40001cea52901d1946
noncomputable def c518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724238887222) c518tll c518tlr
noncomputable def c518trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8a000e8cb94a4074632c002c6316a394a4003a32e929000e8cb000118b565c00280066a3a4a518c651914946319460000033565c002ba316a3
noncomputable def c518trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5401d18d3015118c634e92946318cb452518c632ca8a46318cb4524e8c632ca8a3a318cb4524074632e5293a318cba4a4e8c632e52946318cb
noncomputable def c518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828506306763) c518trl c518trr
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553700096326) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2318ba3103a2003a31680cd8b5666ac0030000), (unpackWindows 7 3 5 0x5451149525294a402a00028000), c518t⟩
theorem c518tll_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tll.values = true := by
  decide +kernel
theorem c518tlr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tlr.values = true := by
  decide +kernel
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724238887222) c518tll c518tlr (by decide +kernel) c518tll_closed c518tlr_closed
theorem c518trl_closed : every (GhostNGram.checkLocal c518M c518S 2) c518trl.values = true := by
  decide +kernel
theorem c518trr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518trr.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828506306763) c518trl c518trr (by decide +kernel) c518trl_closed c518trr_closed
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 2) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553700096326) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 21716668817
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f370023c340cd33340f10fc4f3000c0c300fc0c0d
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303ff0cecf38c33c03830ec30b3c2003b30e
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 21723068817
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30023008f0d3334fcd03c43f100c00f00fc0c0d
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03ff3ce30ccf33c03b30e3c0b0c2cf0b0ce
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 21726268817
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30023c34ccd3f343f100c03f003c4c0d
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcf38c333ccf30ec30b3c2c03b0ce
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part157
