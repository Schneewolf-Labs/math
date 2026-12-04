import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part064
noncomputable def c385M : Machine 4 := unpackMachine4 6191757207
noncomputable def c385tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20d800ebb5003607b3ed41b0a0007b50036003aed41ad800ebb500360001ed41ad80007b50000000004000005a47100001a001ed020d80007b50
noncomputable def c385tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1a75db305ad680f6cc1835a03db305b0680f6cc1000003da4d400680f6cc183607b3ed40000000228100012388a040d680f6cc1
noncomputable def c385tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844720761680) c385tlll c385tllr
noncomputable def c385tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ad800f6cd1836003db3460d6d9f6cc16c1b67db3040d800f6cd1001b67db3040d6d9f6cc16b5a75db3060d69d76cc16c1a75db305ad6d9f6cc1
noncomputable def c385tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x837203ad369b0c80074da037203ad369adc80eb4da0372001d369adc80074da000b691d2280000009696000123a5a5a0dc80074da
noncomputable def c385tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089802) c385tlrl c385tlrr
noncomputable def c385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57610300609) c385tll c385tlr
noncomputable def c385trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20d800e96e6001a75a5b99b0680e96e6036003a5b99ad800e96e6035a03a5b99ad680e96e66b727b3d36a0dc9ecf4da001a03a5b9a0d680e96e6
noncomputable def c385trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6c280000e0e0d6d9e96e66c1b67a5b980d80000383001b67a5b980d6d9e96e66b5a75a5b9a0d69d696e66c1a75a5b99ad6d9e96e6
noncomputable def c385trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57610245862) c385trll c385trlr
noncomputable def c385trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6c1a001e09c0d680078276b5a001e09e0d680078276c28000287c0d81ed2a1f00007b48e0dad80000a1f8360000287c0068000827
noncomputable def c385trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6c28001d76dad80007a2f6b6003da8fdb0a00f67cb035a7b3e09dad69ecf827035a03ae09dad680eb827835a03ae09e0d69ecf827
noncomputable def c385trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1839495207) c385trrl c385trrr
noncomputable def c385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2287606956931) c385trl c385trr
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59222324442) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3d8f691ecf01d7691c0038000), (unpackWindows 10 3 5 0x1b0a41b06b6006c1b06c1ad6b5a06b40068000), c385t⟩
theorem c385tlll_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tlll.values = true := by
  decide +kernel
theorem c385tllr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tllr.values = true := by
  decide +kernel
theorem c385tll_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844720761680) c385tlll c385tllr (by decide +kernel) c385tlll_closed c385tllr_closed
theorem c385tlrl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tlrl.values = true := by
  decide +kernel
theorem c385tlrr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tlrr.values = true := by
  decide +kernel
theorem c385tlr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089802) c385tlrl c385tlrr (by decide +kernel) c385tlrl_closed c385tlrr_closed
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57610300609) c385tll c385tlr (by decide +kernel) c385tll_closed c385tlr_closed
theorem c385trll_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trll.values = true := by
  decide +kernel
theorem c385trlr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trlr.values = true := by
  decide +kernel
theorem c385trl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57610245862) c385trll c385trlr (by decide +kernel) c385trll_closed c385trlr_closed
theorem c385trrl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trrl.values = true := by
  decide +kernel
theorem c385trrr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trrr.values = true := by
  decide +kernel
theorem c385trr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1839495207) c385trrl c385trrr (by decide +kernel) c385trrl_closed c385trrr_closed
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2287606956931) c385trl c385trr (by decide +kernel) c385trl_closed c385trr_closed
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59222324442) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 6191813207
noncomputable def c386tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b60001ed400068007b400360001ed41ad800ebb38000000004000001ed3100036003aece20d800ebb38
noncomputable def c386tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x835a03db3040d680f6cc16b5a03db30400000f69b56c28001ed40000000228100016988a0400680f6cc1
noncomputable def c386tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257005345616) c386tlll c386tllr
noncomputable def c386tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6c32001d369adc80074da8372001d3680005a69696000a7b4d22800000096960372001d36a0d800f6cd1036003db345ad800f6cd1835a75db3040069d76cc1035a75db305ad69d76cc16c1a75db304002800048a
noncomputable def c386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1857171713217) c386tll c386tlr
noncomputable def c386trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3600000e0e0d69d696e66c1a75a5b980d69d696e6836003a5b980069d696e66b5a75a5b980d800e96e6835a03a5b99b0680e96e6035a03a5b99adc80eb4da837203ad36800680e96e66b5a03a5b99ad800e96e6
noncomputable def c386trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6c1c001d76dad80007a2f036003d9d3e0d680eb827035a03ae09dad680eb827001a7b4e09e0d68007827035a001e09dad680078276c28000287e14a00003836b60000287e0d80000a1f001a000209db068007827
noncomputable def c386tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1858110227331) c386trl c386trr
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59190981850) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf63da603ac0038000), (unpackWindows 10 3 5 0x1b0a41b06b6006c1b06c1ad6b5a06b40068000), c386t⟩
theorem c386tlll_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tlll.values = true := by
  decide +kernel
theorem c386tllr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tllr.values = true := by
  decide +kernel
theorem c386tll_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257005345616) c386tlll c386tllr (by decide +kernel) c386tlll_closed c386tllr_closed
theorem c386tlr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tlr.values = true := by
  decide +kernel
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1857171713217) c386tll c386tlr (by decide +kernel) c386tll_closed c386tlr_closed
theorem c386trl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386trl.values = true := by
  decide +kernel
theorem c386trr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386trr.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1858110227331) c386trl c386trr (by decide +kernel) c386trl_closed c386trr_closed
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59190981850) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 6191837207
noncomputable def c387tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20d680f6cc1035a03db305ad680f6cc1000003da6d4000000228100013388a0400680f6cc18360001ed400d80007b506b60001ed41b0a00ebb38000000004000005a67100001a001ed01b0a0007b50
noncomputable def c387tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8372001d369b0c80074da0372001d3680000009696000133a5a59adc80074da000a0001229ad81d76cd1836075db3460d800f6cd1036003db345ad800f6cd1036075db344002da6748a
noncomputable def c387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1857171713217) c387tll c387tlr
noncomputable def c387trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6c280000e0e14a0000383836075a5b980d81d696e66b6075a5b980d800003836b6003a5b99b0680e96e6036003a5b99ad680e96e6001a03a5b980d680e96e6835a03a5b9a0d800e96e6
noncomputable def c387trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6c2803d9d3e14700075db6c1a03ae09db068007827001b699e09e0d80007a2f6b5a001e09c0068000827035a001e09db0a0000a1f6b60000287e0d80000a1f03607b4e87e0d68007827
noncomputable def c387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32322435) c387trl c387trr
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1858782278874) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7b1ed301d7699c0038000), (unpackWindows 10 3 5 0x1b0a41b06b6006c1b06c1ad6b5a06b40068000), c387t⟩
theorem c387tll_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tll.values = true := by
  decide +kernel
theorem c387tlr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tlr.values = true := by
  decide +kernel
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1857171713217) c387tll c387tlr (by decide +kernel) c387tll_closed c387tlr_closed
theorem c387trl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trl.values = true := by
  decide +kernel
theorem c387trr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trr.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32322435) c387trl c387trr (by decide +kernel) c387trl_closed c387trr_closed
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1858782278874) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 8495685387
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c03303f8cfe003cc3130c8c0c000000c00c7c32
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 7855685547
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fef00fc3e30c8c3e03f8cf103c70f100c400000f303cc0c7cf1
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 8303685547
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30f80fef00c0f1000003c00c4c32
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 8943685547
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30c8f3230f8031000003c0cf00f1
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333fff3f0cff33f3ccc0f
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 7919685587
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfb3f23fcb0f2ccc8f3233cb03200c70310cf000000f303cccf0c32
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333cfc3c30ccc3303cf03cff8c03c3f833eccf80fe0ff80c3
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 8559685587
noncomputable def c393tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf033c3cf0c3c000030000f3c3c
noncomputable def c393tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbf3230cbc323ccbcf2
noncomputable def c393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c393tll c393tlr
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333cf0f303fc0ffc3c0f3f0cff333ff80fe33fbcfefffbcf3
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c393t⟩
theorem c393tll_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tll.values = true := by
  decide +kernel
theorem c393tlr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tlr.values = true := by
  decide +kernel
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c393tll c393tlr (by decide +kernel) c393tll_closed c393tlr_closed
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 8815685587
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf0ffc3cc0f33f80f3f03cf320fc4c3230f00000c0003c00c40fe
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 9071821207
noncomputable def c395tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc4003d003c4fc313ccc403f1000c7c0c0f3303cc0000003c000f0c00f031
noncomputable def c395tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0320f0c803fd033f43cfd0c0c8f33d003f4fc3d3c0f43c3d0ccf430fd
noncomputable def c395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c395tll c395tlr
noncomputable def c395trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fe3c00cfcfe3c3f83cfe0cff83c3e003fbfcf2fcccbf0f20c0f830fe
noncomputable def c395trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccfff33cf0cf3cc3ff30ffc33c3c0f3f03cf00f3cc0c300ffc03ffc0f
noncomputable def c395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64515) c395trl c395trr
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c395t⟩
theorem c395tll_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tll.values = true := by
  decide +kernel
theorem c395tlr_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tlr.values = true := by
  decide +kernel
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c395tll c395tlr (by decide +kernel) c395tll_closed c395tlr_closed
theorem c395trl_closed : every (GhostNGram.checkLocal c395M c395S 2) c395trl.values = true := by
  decide +kernel
theorem c395trr_closed : every (GhostNGram.checkLocal c395M c395S 2) c395trr.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64515) c395trl c395trr (by decide +kernel) c395trl_closed c395trr_closed
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 2) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 9711821207
noncomputable def c396tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc40031003c403f1fcc03f0c000003f000ff003fcc0
noncomputable def c396tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfd3ccf400fd0c3f4fc3d0c0f4f03d0f0f4333d
noncomputable def c396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c396tll c396tlr
noncomputable def c396trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fe003f830fe0f3f8303e00ff430320f0c83c3e
noncomputable def c396trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccf3f03cf30f3c33cf00f3f0ccf3330c03c3c0f
noncomputable def c396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c396trl c396trr
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c396t⟩
theorem c396tll_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tll.values = true := by
  decide +kernel
theorem c396tlr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tlr.values = true := by
  decide +kernel
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c396tll c396tlr (by decide +kernel) c396tll_closed c396tlr_closed
theorem c396trl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trl.values = true := by
  decide +kernel
theorem c396trr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trr.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c396trl c396trr (by decide +kernel) c396trl_closed c396trr_closed
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 10991749207
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f80fe30ccc0d0003c0000c4c32
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 10991757207
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c0fe0fc803e30cc03230c80310003c0030340f2
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 10991829207
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f80fe30ccc3d0003c0000c4c32
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 10991837207
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8c3d3cf4c32f303fc00003c00fc00031
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cccc0f3c3c0fe03c83f200f8c33
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 12271821207
noncomputable def c401tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff303f300fc3003c00000003000fc003fc00
noncomputable def c401tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f4f33d0c3f4f03d003c40ff1000f4fc3d
noncomputable def c401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c401tll c401tlr
noncomputable def c401trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cc33fe000cc3c3e0c0c83c320c0f800fe
noncomputable def c401trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33c330f3c33c0c0f3cccc000f0c03c3c0f
noncomputable def c401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c401trl c401trr
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c401t⟩
theorem c401tll_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tll.values = true := by
  decide +kernel
theorem c401tlr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tlr.values = true := by
  decide +kernel
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c401tll c401tlr (by decide +kernel) c401tll_closed c401tlr_closed
theorem c401trl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401trl.values = true := by
  decide +kernel
theorem c401trr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401trr.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c401trl c401trr (by decide +kernel) c401trl_closed c401trr_closed
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 14127709247
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbc0dc0c8c3200c70310003c00f030c0d
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff8c3f33ff3fe03fb0fe0ff8ffe
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 14127709267
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbc0dc0c80310003c00f030c0d
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33fcffef3c80fe0ffbffe
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 14127709447
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233cbc0dc0c8c3200c7c310003c00f0f0c0d
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff0ff8ffe03f8cfef3fbffe
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 14127709467
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb03230cbc3200c4c0d0003c00f0f3c0d
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff0ff8ffe03f8cfef3fbffe
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 14639717207
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fec00cc0d0003c0000c4c32
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 14127733267
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe30fcc3203c83f200c4c0d0003c000030032
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 14127733367
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe30fcc3203c83f200c4c0d0003c000030032
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 14191749207
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8c0df034c3200c4c310003000f003c31
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f300fc0330fccfe30fbc3e03fbcfe
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 14255749207
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc3fc0f80fec3f8c0d30c80310003c00c0c403e
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 14383749207
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc3f000c0fec3fb00300f8c0d30c80310003c00c0c703e
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 14575749207
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0330fc03e03c83f203f8c0d00c80310003c000034c32
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 14639749207
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe300cc0d0003c0000c4c32
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 14703749207
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f300c03f00f80f20fc80fe00c800d3037c000000c0000c4c32
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 14831749207
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30ccc0d0003c0000c4c32
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 14895749207
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef034c32f0cbc310003c0000c4c0d
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330ffcfef0f80fe33f8c33
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 14959749207
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8c32f0c8c0d0003c0000c7c0d
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330ffcfef0f80fe33f8c33
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 15023749207
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3330fc0fe30fbc3e30cfc0d30c80310003c00303403e
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 15215749207
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8c0d3c340cdf303fc00003c00fc00031
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f30ccf3330fc03e3cc80f20fc80fe
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 15279749207
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30ccc0d0003c0000c4c32
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 14319757207
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f03f80f20fc800300c800d3037c000000c0000c4c32
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 14511757207
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fcc3203f800300c400d0000c00f000c0d
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 14639757207
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f03f80f20fc800300c800d3037c000000c0000c4c32
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 15215757207
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0d303430d03c7fc000c400df303f003303c000000c003c00fc0
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f30fc33fffcff33f3cc03f00ccf3e03f8f323f34c3230fbc33
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 15279757207
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc0fe03c83f200cc00d3037c000000c0000c4c32
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 15343757207
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc0f303f80330fcc00d3037c000000c0000c4c32
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 14127813247
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003dfccc4003d00cc40031f00c4f33100330f00cfc03000c000000f000f0303c0cc
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fff0ff0c0fcf3fefcffb303ff03fbf0f2003fb3032cc0f430320c3c803fe
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 14127813367
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40cc00c7cc00003c00fc03fc0
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0fe30fc0f230c83323cc83f2
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 14127813447
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3203f80310003c0003f0c3d
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 14127813487
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3203f80310003c0003f0c3d
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 14127813547
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f4c3df0f4331fff00310fc43fc33f3cfcf0f0000f0003c003f0ffc
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f3ff8c3f33fccfe3fc80fe30c83fd3ff7ffd33c83fe
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 14127821227
noncomputable def c432tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300ccc333ccc003300c0003000f003c0c
noncomputable def c432tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f73f13fc7ff130c7c31ff30031c0c43f1
noncomputable def c432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c432tll c432tlr
noncomputable def c432trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8ffdfff4c32f3f43fd03f70fd33f73fd
noncomputable def c432trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff30ffc3ff3fcffec3f8cfef3fbffe
noncomputable def c432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c432trl c432trr
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c432t⟩
theorem c432tll_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tll.values = true := by
  decide +kernel
theorem c432tlr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tlr.values = true := by
  decide +kernel
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c432tll c432tlr (by decide +kernel) c432tll_closed c432tlr_closed
theorem c432trl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432trl.values = true := by
  decide +kernel
theorem c432trr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432trr.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c432trl c432trr (by decide +kernel) c432trl_closed c432trr_closed
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 14127821247
noncomputable def c433tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xa17c50100000885f44540000000085011596e17d15210f65b85f454840000217d11404f65b000008081596c0008521144dd00000200000000000080004dd000002001596c00002020f65b00021484
noncomputable def c433tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x565b0a17cf513d96c285f3d44565b85f5cf510000000a17d3596d400285f4d3d96e17d73d44f65b4617d13d65b50885f5d14f65b2217d13d65b5000002c84565b2217d13d1596d185f44f596d44617d745
noncomputable def c433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1175965973) c433tll c433tlr
noncomputable def c433trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x3531665b5000074cb9b50b000007020004c000285d5b5130000a1750001400003429b3d90002216d0056617d185b596cf7d185f6565b3c02217d9400057d185f6500564000885b5b3d985f4616d
noncomputable def c433trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x15900009b876cf6400026e1c01597d185b7f0056402216dfdb3d900885b7f6cf65f4616dfd96cf0028597e6d44c0000747d96cf4617d95e00015185f651996cf2217d95e0001400a165f8001300001d37
noncomputable def c433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22046824774) c433trl c433trr
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21483773797) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x1f4610088400a14617c885f85f440008000080000), (unpackWindows 10 3 6 0x3d96c565b6cf64015965b51b5130004d96cf000140000), c433t⟩
theorem c433tll_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tll.values = true := by
  decide +kernel
theorem c433tlr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tlr.values = true := by
  decide +kernel
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1175965973) c433tll c433tlr (by decide +kernel) c433tll_closed c433tlr_closed
theorem c433trl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433trl.values = true := by
  decide +kernel
theorem c433trr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433trr.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22046824774) c433trl c433trr (by decide +kernel) c433trl_closed c433trr_closed
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 2) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21483773797) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 14127821267
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1400002c28001100009f6d85b6000001c0800050087dd550000087dd3c5400000027dd450055400087d7400007dd3c5011555c000849f00000000085018616c000060700000000002000116c000008005557000008085616c000060b0000009f74501
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x55400025dfc55610002db3700554021f5ddd58610001db3700014009f55d8001100001b2f8618400076cdd58610073616e8616c0007358855610073616e0055402cd857955d200000b220001487dd54f855570002cd4a5616c0007358a18610073616e
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184598) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x87c009f21f74000b000200007000080000), (unpackWindows 10 3 6 0x86185586115586185b5616c5557005540011000140000), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 2) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184598) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 14127821327
noncomputable def c435tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03000c3033cc00003c00fc03fc0
noncomputable def c435tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf4c3df0f4031fc33cccff303f1
noncomputable def c435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c435tll c435tlr
noncomputable def c435trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccbffd30c83fd03f4cfdf3f4ffd
noncomputable def c435trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f33f8ffe30fcf3f
noncomputable def c435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c435trl c435trr
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c435t⟩
theorem c435tll_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tll.values = true := by
  decide +kernel
theorem c435tlr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tlr.values = true := by
  decide +kernel
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c435tll c435tlr (by decide +kernel) c435tll_closed c435tlr_closed
theorem c435trl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435trl.values = true := by
  decide +kernel
theorem c435trr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435trr.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c435trl c435trr (by decide +kernel) c435trl_closed c435trr_closed
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 14127821347
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4f3dfcf4c3d00c43f1f0f7cccf033f0cf300000f003f00ff03fcc
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0fcffe30fcf3f03f8c323cc8ffdf3f43fdfff4cfe
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 14127821387
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4f3dfcf4c3d00c43f1f0f7cccf033f0cf300000f003f00ff03fcc
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0fcffe30fcf3f03f8c323cc8ffdf3f43fdfff4cfe
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 14127821427
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f43f130f7c3df3f3ffc0003c00f0f0031
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffe30ffc3f30c80fe0ff4ffdfff4cfe
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 14127821447
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f7c3d0fc4c3d03f7ffc00c7c3c0003c00f3f3c31
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ff8c3ff0fc0fe33f8c323ff7ffdf0cbcfe
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 14127821467
noncomputable def c440tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x16b75f76b9f4bceb7000069f4016b73776b9f4bceb73776b9f4016b700000308bceb7000003080000000000100addb9000001000023900000100016b7000069f4
noncomputable def c440tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xbbb281000003776f281000005f76f28100000df76f281bceb700bbb9f4016b7df76b9f4bceb7df76b9f4016b700bbb9f40000000002281
noncomputable def c440tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3323511719770612) c440tlll c440tllr
noncomputable def c440tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x16b7eefbb5cdbceb701bbb5cd016b7dafbb5cdbceb7dafbb5cdbceb70005ddb5000000005ddc500000dafbb79500000eefbb795016b70005ddb5016b701bbb5cd
noncomputable def c440tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9d6f31777ddd59d6f3eed7ddd5000051777ddd52d6f31777ddd500005eed7ddd500005000dddd52d6f3000dddd59d6f3000dddd52d6f3eed7ddd5
noncomputable def c440tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3323514127627725) c440tlrl c440tlrr
noncomputable def c440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 29079445) c440tll c440tlr
noncomputable def c440trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x2d6ed00002ee5ade75df76bedd000b500bbbeddade7500bbbedd000b55f76beddade755f76beddade7500006edd000b53776beddade753776bedd000b5df76bedd
noncomputable def c440trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9d6f3dafbbaae2d6f301bbbaae9d6f301bbbaae2d6f3dafbbaae2d6f30000049a0001100002ee5000050000048a00000000098969d6f30000049a
noncomputable def c440trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2769588186001125) c440trll c440trlr
noncomputable def c440trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x2d6ed00000ca7000050005daee2d6f30005daee9d6f30005daee00005eefbbabe016b7000096ce9d6f3eefbbaae0000501bbbabe00005dafbbabebceb7000096ce
noncomputable def c440trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xade7500002bf7000b51777dbefade751777dbef000b500002bf7000b5eed7dbef0001100000ca7000b5000ddbefade75000ddbefade75eed7dbef
noncomputable def c440trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2769588185992359) c440trrl c440trrr
noncomputable def c440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 799293128293038) c440trl c440trr
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 777389108957) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0x1777deed7d000dd0005deefbbdafbb01bbb00bbbdf76b5f76b3776b000060000200000), (unpackWindows 11 4 5 0xbceb7016b7ade75000b59d6f32d6f3000119d6ed2d6ed0000500000), c440t⟩
theorem c440tlll_closed : every (GhostNGram.checkLocal c440M c440S 3) c440tlll.values = true := by
  decide +kernel
theorem c440tllr_closed : every (GhostNGram.checkLocal c440M c440S 3) c440tllr.values = true := by
  decide +kernel
theorem c440tll_closed : every (GhostNGram.checkLocal c440M c440S 3) c440tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3323511719770612) c440tlll c440tllr (by decide +kernel) c440tlll_closed c440tllr_closed
theorem c440tlrl_closed : every (GhostNGram.checkLocal c440M c440S 3) c440tlrl.values = true := by
  decide +kernel
theorem c440tlrr_closed : every (GhostNGram.checkLocal c440M c440S 3) c440tlrr.values = true := by
  decide +kernel
theorem c440tlr_closed : every (GhostNGram.checkLocal c440M c440S 3) c440tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3323514127627725) c440tlrl c440tlrr (by decide +kernel) c440tlrl_closed c440tlrr_closed
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 3) c440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 29079445) c440tll c440tlr (by decide +kernel) c440tll_closed c440tlr_closed
theorem c440trll_closed : every (GhostNGram.checkLocal c440M c440S 3) c440trll.values = true := by
  decide +kernel
theorem c440trlr_closed : every (GhostNGram.checkLocal c440M c440S 3) c440trlr.values = true := by
  decide +kernel
theorem c440trl_closed : every (GhostNGram.checkLocal c440M c440S 3) c440trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2769588186001125) c440trll c440trlr (by decide +kernel) c440trll_closed c440trlr_closed
theorem c440trrl_closed : every (GhostNGram.checkLocal c440M c440S 3) c440trrl.values = true := by
  decide +kernel
theorem c440trrr_closed : every (GhostNGram.checkLocal c440M c440S 3) c440trrr.values = true := by
  decide +kernel
theorem c440trr_closed : every (GhostNGram.checkLocal c440M c440S 3) c440trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2769588185992359) c440trrl c440trrr (by decide +kernel) c440trrl_closed c440trrr_closed
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 3) c440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 799293128293038) c440trl c440trr (by decide +kernel) c440trl_closed c440trr_closed
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 3) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 777389108957) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 14127821527
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7c3d03f43f100c433130f4ffcf3f03fcf0f0000f0003c033f3ffc
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f3ff8c3f33fccfe3fc80fe30c83fd3ff7ffd33c83fe
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 14127821547
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f43f130f7c3df3f3ffc0003c00f0f0031
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffe30ffc3f30c80fe0ff4ffdfff4cfe
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 14127821567
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f7ffc00c7c3c0003c00f3f03f1
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffffff8c3ff0fccfef3f8c323ff7ffd03f8ffe
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 14127821587
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f7ffc00c7c3c0003c00f3f03f1
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fccfe3ff8c323ff7ffd03f8c3f
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 14127829207
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30c80fe00c4000f000c3d
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 14127837227
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4c31f0c4c3d3033c0c0003000f000031
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33ffcfef0c80fe33f8c3f
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 14127837247
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff03fb0fe30ff03130f4c0c0003c0000c4c32
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 14127837267
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3230f7c3dc0cbc0c0003c003030031
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30fc0ff33fcffef3c80fe0ffbffe
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 14127837327
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3203f8c3f30300310003c000030c3d
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 14127837427
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c80fe30fc0310003c0030f0c3d
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 14127837447
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0c4c3df0f7c3c0003c0030f0031
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f03f8cfef3fbc3f
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 14127837467
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8c3df0f7c3c0003c0030f0031
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f03f8cfef3fbc3f
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 14127837527
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc30f3c3c0003c000f000fc
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fe30fc0ff33c8ff20cc4c3d30c80fe
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 14127837567
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c80fe30fc0310003c0030f0c3d
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 14127837587
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c80fe30fc0310003c0030f0c3d
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 18351685327
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00c031000000c3030c32
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 18351685387
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fc003300fc0300c4c32000000c30300fe
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 18351685527
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc43310ff0ffcfff00fc33f0c3c00003c0f0f3cfc
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff0ffbc0333c8ff203f8c3f
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 18351685587
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc320000c3c00c40fe
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 18671709207
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2c0c8c3233c8c0d0003c0000c7c0d
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc330ff8ffefff8c3f
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 18671749207
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3330fc0fe30fbc3e30cfc0d30c80310003c00303403e
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 18671821207
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0fc4c3d0003c0000c7c3d
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcc3ff0ffcff33f8ffefff4c3203fbc33
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 18671829207
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfef0cfc3d30c80310003c0030f40fe
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 18671837207
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff0ccc3f03ffc3d30c80310003c0030f40fe
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 18991685327
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff33cc803130c8ccc000030c3f300fe
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 18991685387
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fe3fc80fe3cc833130c8cf2ff303cc3f30ccc00000c0f330031
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30fcff3ffcccf30ccff33f3cfc3f
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 18991685527
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbffc00c4331f3f03fc00003c033f0ffc
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f3fc80fe0ffbc3f
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 18991685587
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0ccc3203fbcfc0000cfc00c4c3f
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 20655685387
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80f1c3c403100000ccc333031
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcf03fc0c30303fb0fef00f303
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 21423685387
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff203f8f320cc4c3233c83cc3f300cc00000c03330031
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cfcff30ccccf330fcf3f
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 20527757427
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4cfcf3f03fc30f3c3c0003c0003000fc
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc03f30ffc3f33c80fe3037c0d30c83fe
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 20527821427
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f40313ff3ffc0fc40fc33f0c3c0003c00f0f3cfc
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcc3f33f8ffef0ffffd30c83fd33f7cfd3ff40fe
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 20527837427
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0031f3f03fc3ff3c3c03f03c00003c0030f0cfc
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fcfff30fc0ff33fcff203f8c3230f7c3d33c83fe
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 20527821447
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4c3df0f40fd3ff003100000fc33f03f1
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcc3ff0ffcff03f8cfe3ff7ffd30c8ffe
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 21103685467
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00cc3200000fc00c4c3e
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 21743685467
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323ff3ffc00c7cfc00000fc33f03fc
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffcfef0f80fe33fbc33
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 20527693547
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc3203f8cfe00c43f100000fc33f03cd
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 20527701547
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc0fe0f34c3233f83f10034cfc00000fc00c40cd
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 20527709547
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc3203f8cfe00c43f100000fc33f03cd
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 20527717547
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8cf20cc43f10f343fc3ff00fc00003c033f0031
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3fe03f8cfe3ff80ff
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 20527733547
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200c43f10f34cfc000030003f0ffc
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3f03f8cfe3ffbc3f
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 20527741547
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3233c83310fc43cd0ff0ffc00000fc33f0031
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff3ff8c3f03f8cfe0ffbc3f
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 20527749547
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc83cd30c83323ff003100000fc33f03f1
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcf3ffcffcff3ff8c3f0fc80fe33fbc3f
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 20527773547
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc3203f8cfe00c43f100000fc33f03fd
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 20527781547
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f43f1f0f4cfdf3f003100000fc33f3c31
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30ffc323ff7ffd30c80fe
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 20527789547
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc3203f8cfe00c43f100000fc33f03fd
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 20527797547
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200c43f10ff43fc00000fc33f0ffc
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f33f8ffe30fccff
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 20527813547
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd30c80310cc43f133f03fc00003c003f0ffc
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff0ff8ffe3fc80fe33f8c3f
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 20527821547
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff3ff80fe33f8c3f0ff40310fc4cfc00000fc3ff0c32
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 20527829547
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fcffe03f8cfe30fcc320fc43fd3ff000003f0cfc00c43f2
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 20719685587
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03f83c300c400003f0c32
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 21359685587
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc80310cc4c3233f03fc00003c003f0ffc
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccc3f33f83fe3ffbc3f
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 21615685587
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8ff20cc43f130c83fc3ff00fc00003c033f0031
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccc3f33f83fe3ffbc3f
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 22511709207
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff30ccc3f03f8cf200f83fec0c80cd0f340310003c003034c32
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 21807773587
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f43fd00c43f103f7cfc3ff3c3c0000c3c33f3ffc
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fccfe30c80fe3ff80ff
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 21807821207
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff3ff80fe33f8c3f3ff4cfd0ff43f1000003103f4c32
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 25071685487
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fccc3203f8ffc0000cfc00c4c3f
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 25455685207
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3f333f8ffe30c800000c43f103f8c3f
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 1337293287
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c80fe33f83f100000cc00c43cd
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 2617293287
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c80fe33f83f100000cc00c43cd
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 3897293287
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fe0003c0ff2003c803f2003f803cd000c800310000000cc00fc43032
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 2) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 7737293287
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c80fe33f83f100000cc00c43cd
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 9017293287
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c80fe33f83f100000cc00c43cd
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 10297293287
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320f3403230c803100000cc0f303f1
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033ccfe03c83f203f8ffe
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 14137293287
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe00fc3cd30c80fe00c43f10000c00033000d
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 15417293287
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe00fcc32f0c80fe30c43f100000cc00c43cd
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 16697293287
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80fe33f83f100000cc00c43cd
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 20537293287
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd00c43310fc40cc00000c00f003cc
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ff803f03fccfe33c8ff203f83fe
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 23097293287
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff33f83f203f8ffe30c83f10f343cc00000cc00c40f2
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 1337293487
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8c0f30cbc3203f8c310fc40fc000300000c43cd
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 2617293487
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc403100000fcc3f3031
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303ccfef3f80fecf34fcd30cb0fe
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 9017293487
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3203f8cfe0fc400d00000fc00c43cd
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part064
