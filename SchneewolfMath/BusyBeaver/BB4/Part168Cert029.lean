import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1805M : Machine 4 := unpackMachine4 777077377
noncomputable def c1805tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x34db1e19834557478660d00001e1981400019966052cdb1e198340154001e052cdb00078140000000060000066071807d52001e0534db0007814
noncomputable def c1805tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb36c0000a05f57e6199547d520000a0405500002817d7598660d00556619954b36d98660d34db6619834557598660d1557e619954
noncomputable def c1805tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2155299838004) c1805tlll c1805tllr
noncomputable def c1805tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd36c7865b074db00076c17d74001db06cdb1e196c101550cc2a740554b30a9d0000000ca0400040e32817d5e0002a76cdb00076c1
noncomputable def c1805tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x555e03c2b96cdb66196c955759865b25f5d66196c9b36c7865b2555d1e196c9d36d9865b06cdb66596c1d36d9965b05f5d1e196c9
noncomputable def c1805tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3082551400129) c1805tlrl c1805tlrr
noncomputable def c1805tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3632200155777) c1805tll c1805tlr
noncomputable def c1805trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x10cc0e0aa9280003822a8a0000e09b6280003827d5f2cc2b95557c332ae5555f0cc2b95f57c330ae5555f2cc2b95f57c332ae5
noncomputable def c1805trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6d9a03c3368002c332caa2aab0ccb4faafac332d3eae9a0002c7aafa80f0d26000a0001438002e60750e6d9a0002c7800280f0caa
noncomputable def c1805trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78840706) c1805trll c1805trlr
noncomputable def c1805trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aab0cc33a9b66cb30b66ae9b2cc2d99b66c332b66ae9a03c2d99b66c330b666d9b0cc336aba6c330cda6d9a03c2d9aba6c330b66
noncomputable def c1805trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xabeb9865f2caaae6597c3abeb9965f0eafa9e197cbabea7865f0caaae6197c3abea000120eafa80077c32aaa7865f0eafae6197c3
noncomputable def c1805trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953531559146) c1805trrl c1805trrr
noncomputable def c1805tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2999632989402) c1805trl c1805trr
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153792867045) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x332ce6193c330cca598433001e1981c0038000), (unpackWindows 14 3 5 0x1f5d2abad36d66daafa95557d5eaabeba6b6cd0154faa40028000), c1805t⟩
theorem c1805tlll_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tlll.values = true := by
  decide +kernel
theorem c1805tllr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tllr.values = true := by
  decide +kernel
theorem c1805tll_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2155299838004) c1805tlll c1805tllr (by decide +kernel) c1805tlll_closed c1805tllr_closed
theorem c1805tlrl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tlrl.values = true := by
  decide +kernel
theorem c1805tlrr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tlrr.values = true := by
  decide +kernel
theorem c1805tlr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3082551400129) c1805tlrl c1805tlrr (by decide +kernel) c1805tlrl_closed c1805tlrr_closed
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3632200155777) c1805tll c1805tlr (by decide +kernel) c1805tll_closed c1805tlr_closed
theorem c1805trll_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trll.values = true := by
  decide +kernel
theorem c1805trlr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trlr.values = true := by
  decide +kernel
theorem c1805trl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78840706) c1805trll c1805trlr (by decide +kernel) c1805trll_closed c1805trlr_closed
theorem c1805trrl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trrl.values = true := by
  decide +kernel
theorem c1805trrr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trrr.values = true := by
  decide +kernel
theorem c1805trr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953531559146) c1805trrl c1805trrr (by decide +kernel) c1805trrl_closed c1805trrr_closed
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2999632989402) c1805trl c1805trr (by decide +kernel) c1805trl_closed c1805trr_closed
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153792867045) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 1033077377
noncomputable def c1806tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cf4cf3d003c403f1300f4c3cc33f30c0cc000c00cf003330c031
noncomputable def c1806tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f3cffcf3033cc3cf3cf30c03830ce00cc833320fcc83cce
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1806t⟩
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tl.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tr.values = true := by
  decide +kernel
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 73117377
noncomputable def c1807tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333000cc303300ccc33030c30c000c00cf030030cf0c
noncomputable def c1807tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3d003c403f1300f4c33133f30c031330c4cf31
noncomputable def c1807tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1807tll c1807tlr
noncomputable def c1807trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc83332cccc83f320f0cb3c3233cf43032cc0c80332
noncomputable def c1807trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc30c3383cce0c30c300ecf3cb33f2cffc83c0e
noncomputable def c1807tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1807trl c1807trr
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1807t⟩
theorem c1807tll_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tll.values = true := by
  decide +kernel
theorem c1807tlr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tlr.values = true := by
  decide +kernel
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1807tll c1807tlr (by decide +kernel) c1807tll_closed c1807tlr_closed
theorem c1807trl_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807trl.values = true := by
  decide +kernel
theorem c1807trr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807trr.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1807trl c1807trr (by decide +kernel) c1807trl_closed c1807trr_closed
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 137117377
noncomputable def c1808tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f400f100fc40ccc000c00cf030330c031
noncomputable def c1808tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30c3cce0c30c300ecc0c803320ccc830ce
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1808t⟩
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tl.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tr.values = true := by
  decide +kernel
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 201117377
noncomputable def c1809tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x71c51b41b40f217146d06d03c60f60741b40f217141d06d03c50f60741b40f057146d06d03c15c50741b40f183d80001d01400000741b4050014c0001d0140000000000c0000006d01c30050f6000074051c7141d06d03c
noncomputable def c1809tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x41b7d3150053106d05c7400000000c50150f600000140583d8000005010000101c3140402216d06df7002285b41b7dc0021c6d06df7060f61b41b40f000056d06df7002271b41b7dc0014c00000501
noncomputable def c1809tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 356071797870652) c1809tlll c1809tllr
noncomputable def c1809tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x143d86d06cf4160f61b41b3d05c7146d06cf4160f60741b3d0457146d06cf4185c51b41b3d05c7141d06cf4185c50741b3d0583d80001cf4185c5000073d0543d80001cf4115c50741b3d0543d81d06cf41
noncomputable def c1809tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2146d06cb7d02251b41b2df402141d06cb7d0002106df85c4002241b7e17102250741b2df6284c41b4176d21c5106d05db627140074176d8a13001d05db487140074176d2213106d05db6271441b4176d
noncomputable def c1809tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 149860006500205) c1809tlrl c1809tlrr
noncomputable def c1809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 500363690102593) c1809tll c1809tlr
noncomputable def c1809trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x89c6d06d42e0001401d06cc8089c1d06d42e3d83c00006078021c1d06d42e00871b41b50b8000500000c0e00015b4073038f605000007020008906df4e145305000007020000106d01c09c50f0000181e
noncomputable def c1809trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x871c41b4145e89c7106d0517a285c0074145e89c7001d05178885c0074145e0057106d05178885c41b41b528a17106d06d48871c41b41b520008906df5138015c41b41b5289c7106d06d48871c0074145e
noncomputable def c1809trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 35462304846) c1809trll c1809trlr
noncomputable def c1809trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2216d06cc7e02285b41b31f802211d06cc7e7143d06d061b8f60f41b4186e02284741b31f8f60f41b41b627143c01d061b8f60f00741b628a17106d05179c50f00741b627143d06d06d88f60f0074186e
noncomputable def c1809trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x89c6d05dc5300001b7d38a2c089c1d05dc530008906cb714c021c1d05dc5300871b417714c02216d05dc3302285b41770cc08a11d05dc3300001b7d3888c02211d05dc3300015b41770cc000841b2dc53
noncomputable def c1809trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1844758531) c1809trrl c1809trrr
noncomputable def c1809tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 149929820689502) c1809trl c1809trr
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 35462304645) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x41b7db41b1d06d06d000741b4070001c0000), (unpackWindows 21 3 6 0x2202284022102272285c22172271c21c70021c0057183d850f62171471c5057143d83dc50f005300008000140000), c1809t⟩
theorem c1809tlll_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tlll.values = true := by
  decide +kernel
theorem c1809tllr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tllr.values = true := by
  decide +kernel
theorem c1809tll_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 356071797870652) c1809tlll c1809tllr (by decide +kernel) c1809tlll_closed c1809tllr_closed
theorem c1809tlrl_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tlrl.values = true := by
  decide +kernel
theorem c1809tlrr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tlrr.values = true := by
  decide +kernel
theorem c1809tlr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 149860006500205) c1809tlrl c1809tlrr (by decide +kernel) c1809tlrl_closed c1809tlrr_closed
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 500363690102593) c1809tll c1809tlr (by decide +kernel) c1809tll_closed c1809tlr_closed
theorem c1809trll_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809trll.values = true := by
  decide +kernel
theorem c1809trlr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809trlr.values = true := by
  decide +kernel
theorem c1809trl_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 35462304846) c1809trll c1809trlr (by decide +kernel) c1809trll_closed c1809trlr_closed
theorem c1809trrl_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809trrl.values = true := by
  decide +kernel
theorem c1809trrr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809trrr.values = true := by
  decide +kernel
theorem c1809trr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1844758531) c1809trrl c1809trrr (by decide +kernel) c1809trrl_closed c1809trrr_closed
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 149929820689502) c1809trl c1809trr (by decide +kernel) c1809trl_closed c1809trr_closed
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 35462304645) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 393117377
noncomputable def c1810tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcc03330cccc30f30030c000c000f0033c0c0cc
noncomputable def c1810tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf4c03d330f400f1330c4c33133cc403f1
noncomputable def c1810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1810tll c1810tlr
noncomputable def c1810trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f2cccc83f32cfcc80332cc0c80c32cf0c83332
noncomputable def c1810trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30c3cce0c30c3c0eccfcb3ff20c03830ce
noncomputable def c1810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1810trl c1810trr
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1810t⟩
theorem c1810tll_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tll.values = true := by
  decide +kernel
theorem c1810tlr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tlr.values = true := by
  decide +kernel
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1810tll c1810tlr (by decide +kernel) c1810tll_closed c1810tlr_closed
theorem c1810trl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trl.values = true := by
  decide +kernel
theorem c1810trr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trr.values = true := by
  decide +kernel
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1810trl c1810trr (by decide +kernel) c1810trl_closed c1810trr_closed
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 457117377
noncomputable def c1811tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf4c33d003c403f1300f403cc300c4c0cc000c00cf0033300331
noncomputable def c1811tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c3cc30c3383cce0c30c30f20f3c83332cc0c8033203cc8300e
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1811t⟩
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tl.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tr.values = true := by
  decide +kernel
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 521117377
noncomputable def c1812tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33330c0cc033330ccc333c03cf0000c00cf0c33c33cf0
noncomputable def c1812tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f1333c403f1c0fc40cf1003c700f1303c70cf1
noncomputable def c1812tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1812tlll c1812tllr
noncomputable def c1812tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cf4c33df0cf4cf3d33fc4c03dccfc40ff1c3fc7c03d
noncomputable def c1812tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc332cc0c80332c0cc8c3fd333f403fdc0ff4cffd
noncomputable def c1812tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1812tlrl c1812tlrr
noncomputable def c1812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1812tll c1812tlr
noncomputable def c1812trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c38300ecc038030e33cc83f32cccc80f32c3ccb3f32
noncomputable def c1812trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ce0fc3b3f0e0c33b0f0e0cc3b330e03c38cf0e
noncomputable def c1812trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c1812trll c1812trlr
noncomputable def c1812trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c30f3fce0c30f30c30cf3b33ce0f33b3cce3f3383fce
noncomputable def c1812trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3c3f0ccfc30ff0f33c3cf30cfcc30cf0c0fc3
noncomputable def c1812trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c1812trrl c1812trrr
noncomputable def c1812tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c1812trl c1812trr
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c1812t⟩
theorem c1812tlll_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tlll.values = true := by
  decide +kernel
theorem c1812tllr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tllr.values = true := by
  decide +kernel
theorem c1812tll_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1812tlll c1812tllr (by decide +kernel) c1812tlll_closed c1812tllr_closed
theorem c1812tlrl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tlrl.values = true := by
  decide +kernel
theorem c1812tlrr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tlrr.values = true := by
  decide +kernel
theorem c1812tlr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1812tlrl c1812tlrr (by decide +kernel) c1812tlrl_closed c1812tlrr_closed
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1812tll c1812tlr (by decide +kernel) c1812tll_closed c1812tlr_closed
theorem c1812trll_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812trll.values = true := by
  decide +kernel
theorem c1812trlr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812trlr.values = true := by
  decide +kernel
theorem c1812trl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c1812trll c1812trlr (by decide +kernel) c1812trll_closed c1812trlr_closed
theorem c1812trrl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812trrl.values = true := by
  decide +kernel
theorem c1812trrr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812trrr.values = true := by
  decide +kernel
theorem c1812trr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c1812trrl c1812trrr (by decide +kernel) c1812trrl_closed c1812trrr_closed
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c1812trl c1812trr (by decide +kernel) c1812trl_closed c1812trr_closed
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 713117377
noncomputable def c1813tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03d003c403f130cc4cfcc300c4cf3103330ff0c30330f00c000c00cf03cc30c3cc
noncomputable def c1813tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf30f33830f30f03b3ff20c03830cecf3c83f32cc3c8033233cf730320cccb33f2
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1813t⟩
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tl.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tr.values = true := by
  decide +kernel
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 841117377
noncomputable def c1814tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x765d8520ba0007614a2e8001d8500540007614000000006000005d871800001765c601cba0007614
noncomputable def c1814tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x82e9765d8b0b985d9762c72e9765d8b28ba1d9762c2e60765d8b1cba1d9762c82e8765d8b00075d9762c
noncomputable def c1814tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1910076972) c1814tlll c1814tllr
noncomputable def c1814tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x150cbb267400030e32810000cb8ca068ba0000281000b765f590054000028182e80000a040000003281
noncomputable def c1814tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2e61765d6c60ba1d975b1a2e8765d6c4b981d975b172e8001d6c60ba00075b1a2e8001d6c5cba1d975b1
noncomputable def c1814tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796716463537) c1814tlrl c1814tlrr
noncomputable def c1814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798806201900) c1814tll c1814tlr
noncomputable def c1814trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d0a0000e080075d975e92a0a0000e0805432ec9dd82e9765d6c68ba5d975b1015003b27740071d975e9
noncomputable def c1814trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa03b2e8b3058000a1e5d160002878002dd9740e000a0001038002dd8740e000a765d03800032fa716
noncomputable def c1814trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53396354) c1814trll c1814trlr
noncomputable def c1814trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcc16cbb2f4974580ecbd20396cbb2f480e580ecbd20172cbb2f0805c80ec84e0172cbb213b30580ecbd2
noncomputable def c1814trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb764f28d745b2eca5e000a764f28c0e5b2eca5e039603b297b30580eca5e5d1603b297b305b2eca5e
noncomputable def c1814trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599257627602) c1814trrl c1814trrr
noncomputable def c1814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53398458) c1814trl c1814trr
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974172480945) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1765cecbb2ec01d9761c0038000), (unpackWindows 12 3 5 0x17345d20ba39742e600039745e60b039602a00028000), c1814t⟩
theorem c1814tlll_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tlll.values = true := by
  decide +kernel
theorem c1814tllr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tllr.values = true := by
  decide +kernel
theorem c1814tll_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1910076972) c1814tlll c1814tllr (by decide +kernel) c1814tlll_closed c1814tllr_closed
theorem c1814tlrl_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tlrl.values = true := by
  decide +kernel
theorem c1814tlrr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tlrr.values = true := by
  decide +kernel
theorem c1814tlr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796716463537) c1814tlrl c1814tlrr (by decide +kernel) c1814tlrl_closed c1814tlrr_closed
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798806201900) c1814tll c1814tlr (by decide +kernel) c1814tll_closed c1814tlr_closed
theorem c1814trll_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trll.values = true := by
  decide +kernel
theorem c1814trlr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trlr.values = true := by
  decide +kernel
theorem c1814trl_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53396354) c1814trll c1814trlr (by decide +kernel) c1814trll_closed c1814trlr_closed
theorem c1814trrl_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trrl.values = true := by
  decide +kernel
theorem c1814trrr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trrr.values = true := by
  decide +kernel
theorem c1814trr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599257627602) c1814trrl c1814trrr (by decide +kernel) c1814trrl_closed c1814trrr_closed
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53398458) c1814trl c1814trr (by decide +kernel) c1814trl_closed c1814trr_closed
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974172480945) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 1033117377
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf400f100fc4c03d0333003cc000c00cf030330c031
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf30c3383cce0c3cc0f32cc0c803320ccc8300e
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 1097117377
noncomputable def c1816tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff4c3fd303f4c03d30cf4ccfd00fc4c031003c4c0cc000c00cf0033300ff1
noncomputable def c1816tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc3ff30f3cc3fce0c3cc33f30f338300e0c338033233ff730320ccc833ce
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1816t⟩
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tl.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tr.values = true := by
  decide +kernel
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 1161117377
noncomputable def c1817tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1300c400f100fc4c0cc000c00cf003fc00ccc
noncomputable def c1817tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff403fd30ff40cfd30cf400fd303f4ccfd
noncomputable def c1817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1817tll c1817tlr
noncomputable def c1817trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3830ce0f3380ff2cc0c803320ccc8300e
noncomputable def c1817trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc3cf303f383fce0c3cc03f3
noncomputable def c1817tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1817trl c1817trr
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1817t⟩
theorem c1817tll_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817tll.values = true := by
  decide +kernel
theorem c1817tlr_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817tlr.values = true := by
  decide +kernel
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1817tll c1817tlr (by decide +kernel) c1817tll_closed c1817tlr_closed
theorem c1817trl_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817trl.values = true := by
  decide +kernel
theorem c1817trr_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817trr.values = true := by
  decide +kernel
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1817trl c1817trr (by decide +kernel) c1817trl_closed c1817trr_closed
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 72973397
noncomputable def c1818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f103330cc00c00f0c3c3031
noncomputable def c1818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf033038cceffc700d30cbcce
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1818t⟩
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tl.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tr.values = true := by
  decide +kernel
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 72981397
noncomputable def c1819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc703103c70f103330cc00c00f0c3c0031
noncomputable def c1819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf033038cceffc700d30cbcce
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1819t⟩
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tl.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tr.values = true := by
  decide +kernel
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 72989397
noncomputable def c1820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f103330cc00c00f0c3c3031
noncomputable def c1820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf033038ccec03403230cbcce
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1820t⟩
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tl.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tr.values = true := by
  decide +kernel
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 72997397
noncomputable def c1821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f103330cc00c00f0c3c3031
noncomputable def c1821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03333bccec034c323038003
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1821t⟩
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tl.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tr.values = true := by
  decide +kernel
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 73013397
noncomputable def c1822tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdef14bc1ae153c00076b800114bc1ae01bc52f06b801760052ea153d8014ba800000000600055000771400014bc1c5005c00076b8
noncomputable def c1822tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54d400027440005e0dda106d40a5e7077b502979c10000000ca04bb50000a1d06d54bc1d337b552f074c01540000a067b50000a1d
noncomputable def c1822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457336121164) c1822tll c1822tlr
noncomputable def c1822trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x176001d4d8aa280003829aa60000e08002800050edef77837784002829786ddaa603b778400dde0dde106f778377876a9829786d
noncomputable def c1822trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdef7783b0af6a980eec2b0037783b0ac1bdde0ec2bdaa600515780005e0e40300374bc14d81bdd2f0536def74bc14d800280eec2b
noncomputable def c1822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1459617822006) c1822trl c1822trr
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672062945) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x29700294bc00038000), (unpackWindows 12 3 5 0xdef60ded53d80bb0037b54f7b5036a54d402a80028000), c1822t⟩
theorem c1822tll_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tll.values = true := by
  decide +kernel
theorem c1822tlr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tlr.values = true := by
  decide +kernel
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457336121164) c1822tll c1822tlr (by decide +kernel) c1822tll_closed c1822tlr_closed
theorem c1822trl_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822trl.values = true := by
  decide +kernel
theorem c1822trr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822trr.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1459617822006) c1822trl c1822trr (by decide +kernel) c1822trl_closed c1822trr_closed
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672062945) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 73037397
noncomputable def c1823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc4cf103c70f1f3c40ccc3300f000c3030c3c3031
noncomputable def c1823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c303300fc03cc0fc0e3338c32ffc700d303bcce
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1823t⟩
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tl.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tr.values = true := by
  decide +kernel
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 73069397
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f103330cc00c00f0c3c3031
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf033038cceffc703d30cbcce
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 73077397
noncomputable def c1825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc4cf103c70f1f3c40ccc3300f000c3030c3c3031
noncomputable def c1825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03300c303cc0fc0e3338c32ffc703d303bcce
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1825t⟩
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tl.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tr.values = true := by
  decide +kernel
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 73093397
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f103fc4c031303300fcc003c433f003fc0f0f0000c0c0f000fc03ff0
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c0f033c33833ce0ff38cffdcc0c833fd303f4c3fd03ff4300e
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 73101397
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1c3c4cf1f3c70ccc0c70f000c00f003300f1
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0fcce0c0f303303bc0effc703d30c8cce
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 73117397
noncomputable def c1828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f133c40f1c3c7cf1c33300c03300f000c3030c3c3031
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33c0c303cc0ff03300cccef338c0ec0f4c32f03bc03
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1828t⟩
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tl.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 136965397
noncomputable def c1829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0cc323038303c0c40f100c00ccc3330f1
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1829t⟩
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  decide +kernel
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 200973397
noncomputable def c1830tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc333ff000300cc0fc33f000c00f0c3c0ff0
noncomputable def c1830tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334ff1ffc700dc3c43f1cf3303103c73f1
noncomputable def c1830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1830tll c1830tlr
noncomputable def c1830trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303b0f20fcb3f200c8c32cf34fcdff340f2
noncomputable def c1830trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0c003f338fceff3b003
noncomputable def c1830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1830trl c1830trr
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1830t⟩
theorem c1830tll_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tll.values = true := by
  decide +kernel
theorem c1830tlr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tlr.values = true := by
  decide +kernel
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1830tll c1830tlr (by decide +kernel) c1830tll_closed c1830tlr_closed
theorem c1830trl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830trl.values = true := by
  decide +kernel
theorem c1830trr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830trr.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1830trl c1830trr (by decide +kernel) c1830trl_closed c1830trr_closed
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 200981397
noncomputable def c1831tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303103330cc00c4ff000c03f0cfc3ff0
noncomputable def c1831tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33400dc034ff1c3c43f1cfc7ff1
noncomputable def c1831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1831tll c1831tlr
noncomputable def c1831trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fcbfcd0f373cd3f34c32
noncomputable def c1831trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0ffce333bcce3f38303
noncomputable def c1831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1831trl c1831trr
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1831t⟩
theorem c1831tll_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tll.values = true := by
  decide +kernel
theorem c1831tlr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlr.values = true := by
  decide +kernel
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1831tll c1831tlr (by decide +kernel) c1831tll_closed c1831tlr_closed
theorem c1831trl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trl.values = true := by
  decide +kernel
theorem c1831trr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trr.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1831trl c1831trr (by decide +kernel) c1831trl_closed c1831trr_closed
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 200989397
noncomputable def c1832tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c7ff003330cc0fc33f000c00f0c3c0ff0
noncomputable def c1832tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3700d03370cd3fc7ff1c3c43f1cfc400d
noncomputable def c1832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1832tll c1832tlr
noncomputable def c1832trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e03383f2cfc800e30c80f23f37fcd00cb0f2
noncomputable def c1832trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03cf38fce333bcce0f3bfce
noncomputable def c1832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1832trl c1832trr
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1832t⟩
theorem c1832tll_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tll.values = true := by
  decide +kernel
theorem c1832tlr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tlr.values = true := by
  decide +kernel
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1832tll c1832tlr (by decide +kernel) c1832tll_closed c1832tlr_closed
theorem c1832trl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832trl.values = true := by
  decide +kernel
theorem c1832trr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832trr.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1832trl c1832trr (by decide +kernel) c1832trl_closed c1832trr_closed
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 201013397
noncomputable def c1833tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc003300ccc03c30000c03030cc0c33c30
noncomputable def c1833tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333333ff03033333f00fcc33f300cfc03ff0
noncomputable def c1833tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3888) c1833tlll c1833tllr
noncomputable def c1833tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x334c30d33c34c00d30fc4cff1330340cf1003c4c0f130cc4cfcc300c4cc3133cc4ccf1
noncomputable def c1833tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1833tll c1833tlr
noncomputable def c1833trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc8c3f2ccfc8ccf2303cb30f2cf3cb3332cc0cb3c3203f340ccd33334c3cd33f373f32
noncomputable def c1833trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc0f33030fc0f3fcecf33b33ce0cc0f3f0eccc383f0ecf038300ecc0383c0e0cc3b30ce
noncomputable def c1833tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1833trl c1833trr
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1833t⟩
theorem c1833tlll_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tlll.values = true := by
  decide +kernel
theorem c1833tllr_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tllr.values = true := by
  decide +kernel
theorem c1833tll_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3888) c1833tlll c1833tllr (by decide +kernel) c1833tlll_closed c1833tllr_closed
theorem c1833tlr_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tlr.values = true := by
  decide +kernel
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1833tll c1833tlr (by decide +kernel) c1833tll_closed c1833tlr_closed
theorem c1833trl_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833trl.values = true := by
  decide +kernel
theorem c1833trr_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833trr.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1833trl c1833trr (by decide +kernel) c1833trl_closed c1833trr_closed
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 201029397
noncomputable def c1834tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c4c3cc03330cccc33f303ff00033003f0000c00cf00cfc0c0cc
noncomputable def c1834tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcd33f34cccd33c34c0cd30f34c00d3303403f133cc400f103fc4c30d
noncomputable def c1834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1834tll c1834tlr
noncomputable def c1834trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf2333c8c0f2cfcc800f2cc3cb333203ccb3c32cc0c83c320ccc83f32
noncomputable def c1834trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33030fc0c3fce0f33833ce00c0c300e0f038cff230fcb33f2cffc830ce
noncomputable def c1834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1834trl c1834trr
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1834t⟩
theorem c1834tll_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tll.values = true := by
  decide +kernel
theorem c1834tlr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tlr.values = true := by
  decide +kernel
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1834tll c1834tlr (by decide +kernel) c1834tll_closed c1834tlr_closed
theorem c1834trl_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834trl.values = true := by
  decide +kernel
theorem c1834trr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834trr.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1834trl c1834trr (by decide +kernel) c1834trl_closed c1834trr_closed
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 201037397
noncomputable def c1835tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f34cfcd03fc4c0cd30f34c0cc300c40ff0000c033f00ffc000f1
noncomputable def c1835tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf030fc0c33ce0ff38330303fc8cff2303c803f230fc8300e
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1835t⟩
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tl.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tr.values = true := by
  decide +kernel
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 201069397
noncomputable def c1836tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c40ccc330ff000c03f0cfc3ff0
noncomputable def c1836tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff703dc3f4ff1c3c43f1cfc7ff1
noncomputable def c1836tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1836tll c1836tlr
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0ffcef338fce0c0cc0e0fcb3f203c8ffdfff4c32c3c8cce
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1836t⟩
theorem c1836tll_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tll.values = true := by
  decide +kernel
theorem c1836tlr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tlr.values = true := by
  decide +kernel
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1836tll c1836tlr (by decide +kernel) c1836tll_closed c1836tlr_closed
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 201093397
noncomputable def c1837tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300c400f103fc43ff0000c033f003fc0c0cc
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c33ce0ff38c0f203ff4cffdcc0c8300e
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1837t⟩
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tl.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 201101397
noncomputable def c1838tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf103330ccc0c4ff000c03f0cfc3ff0
noncomputable def c1838tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7ff1c0f73f133c7cf10fc4ff1
noncomputable def c1838tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1838tll c1838tlr
noncomputable def c1838trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ec3c83f2cfc8c32cff4ffdfff40f2
noncomputable def c1838trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0ffce333bcce3f38303
noncomputable def c1838tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1838trl c1838trr
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1838t⟩
theorem c1838tll_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tll.values = true := by
  decide +kernel
theorem c1838tlr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tlr.values = true := by
  decide +kernel
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1838tll c1838tlr (by decide +kernel) c1838tll_closed c1838tlr_closed
theorem c1838trl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838trl.values = true := by
  decide +kernel
theorem c1838trr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838trr.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1838trl c1838trr (by decide +kernel) c1838trl_closed c1838trr_closed
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 201109397
noncomputable def c1839tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fd03ff400f103fc4c0fd303300fcc000c033f003fc0c031
noncomputable def c1839tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330303c0c300e0cf383fce0cfc80ff2cc0c8c0f200fc83ff2
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1839t⟩
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tl.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tr.values = true := by
  decide +kernel
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 201117397
noncomputable def c1840tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x77ee65718a0000b9d01580000a0718a00002810000000ca0518c00efde0c63003bf78318a0007814000000006000560007814000a03bf783b8c00efde0
noncomputable def c1840tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31428000382000a000183b1dc1dfbee1022803bd7b4ac28000382463077efb8718c1dfbee1c758001eef518a0007bbd023077efb87b8c1dfbee1
noncomputable def c1840tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4091493223325) c1840tll c1840tlr
noncomputable def c1840trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfdcd00c00280f0c33463a03bd9bb18e80ef66eee3a03bd9bbb8c0000a5e4630001e9780041dfba4e0170001df0b18c00077c2c630000297b1dc0007a5e
noncomputable def c1840trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31dc0017c53023003df14d18c0017c53c630005f14fb8c0017c53463003c314f18c00f0c53c63a03df0cfb8e80f7c33001077af14fb8c00f0c53
noncomputable def c1840tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1206484171827) c1840trl c1840trr
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37581945390) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3bf603bc0038000), (unpackWindows 13 3 5 0x771dc63a8c771dc7718c6308c6008c6314015800200028000), c1840t⟩
theorem c1840tll_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tll.values = true := by
  decide +kernel
theorem c1840tlr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tlr.values = true := by
  decide +kernel
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4091493223325) c1840tll c1840tlr (by decide +kernel) c1840tll_closed c1840tlr_closed
theorem c1840trl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840trl.values = true := by
  decide +kernel
theorem c1840trr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840trr.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1206484171827) c1840trl c1840trr (by decide +kernel) c1840trl_closed c1840trr_closed
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37581945390) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 1544965397
noncomputable def c1841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c00f3c0c303cc0c0c330c80f1c3c70cc00c00ccc0c4c0e
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1841t⟩
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  decide +kernel
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 2824965397
noncomputable def c1842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030f0c3cc0cc0e0c0cf03c3c703103c70cc00c00cc00c4c32
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1842t⟩
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  decide +kernel
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 7944965397
noncomputable def c1843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c70cc00c30300333031
noncomputable def c1843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0c0c3c30f303303bc0e0c0cf03
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1843t⟩
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tl.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tr.values = true := by
  decide +kernel
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 9224965397
noncomputable def c1844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030f0c3cc0cc0e0c0cf03c3c703103c70cc00c00cc00c4c32
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1844t⟩
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  decide +kernel
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 15624965397
noncomputable def c1845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8cf103c70f1f3c7cccc0c70cc00c00cc3330c31
noncomputable def c1845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f00fc33fccfff03030f303f0383033c0f0c3
noncomputable def c1845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1845tl c1845tr
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1845t⟩
theorem c1845tl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tl.values = true := by
  decide +kernel
theorem c1845tr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tr.values = true := by
  decide +kernel
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1845tl c1845tr (by decide +kernel) c1845tl_closed c1845tr_closed
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 16904965397
noncomputable def c1846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03f3c0c303cc0c0c330c80f1c3c70cc00c00ccc0c4c0e
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1846t⟩
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  decide +kernel
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 22024965397
noncomputable def c1847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03f3c0c303cc0c0c330c80f1c3c70cc00c00ccc0c4c0e
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1847t⟩
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  decide +kernel
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 392965397
noncomputable def c1848tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c73032330c4c33133cc4c3cc33f30c0cc000c00c0c33330c031
noncomputable def c1848tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0c300e0f0380003cf3cb33f2ccccb3f32cc3cb3ff2
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1848t⟩
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tl.values = true := by
  decide +kernel
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tr.values = true := by
  decide +kernel
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 456973397
noncomputable def c1849tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1003c4c0f1033c4c0cc000c00330c0cc0c031
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0f330e0cc0f300e3303730320c038330e
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1849t⟩
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tl.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 456981397
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1030340c3100cc40f3100f300fcc000c0c0cc03330c031
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c300e00c0c33030f3c833f20ccc83f320c3c83ff2
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
