import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c4645M : Machine 4 := unpackMachine4 22691357277
noncomputable def c4645tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xbb80003aa5017601cf2b400066f3c9d000139cf2740005e73c9d000a000ea94000000328100003abca0770480001800000000060005480001800176000e1500004f37695
noncomputable def c4645tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3e6f39e7000a39e6fbc003ce739e7017601d570cbb580039d7000f79ce79c0005e79383000001d5e5c00066ed3832ee000012380028075dbe000139e4e0c003cf379b7
noncomputable def c4645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c4645tl c4645tr
noncomputable def c4645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xe799e6e01d7379de739ce601cc0018000), (unpackWindows 4 3 5 0x1765dc00028000), c4645t⟩
theorem c4645tl_closed : every (GhostNGram.checkLocal c4645M c4645S 2) c4645tl.values = true := by
  decide +kernel
theorem c4645tr_closed : every (GhostNGram.checkLocal c4645M c4645S 2) c4645tr.values = true := by
  decide +kernel
theorem c4645t_closed : every (GhostNGram.checkLocal c4645M c4645S 2) c4645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c4645tl c4645tr (by decide +kernel) c4645tl_closed c4645tr_closed
noncomputable def c4645 : VerifiedNonhalting4 := ⟨c4645M,
  GhostNGram.check_neverHalts c4645M c4645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4645t_closed)⟩
noncomputable def c4646M : Machine 4 := unpackMachine4 22819357277
noncomputable def c4646tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f303fcc03f330fcc33f3330cc3c330f030000c330300c333f0cc
noncomputable def c4646tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff13ffc4cff1f3fc43ff1c03c40ff13ff33ffcc003c70ff1
noncomputable def c4646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c4646tll c4646tlr
noncomputable def c4646trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fef0ff8303e00ffb03fecc3f4c03e303f7c0fd0c3f7c03e
noncomputable def c4646trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fff0ffff3f300fff03ff0cfcf33f3ccff8f3fefcff8f3f3
noncomputable def c4646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c4646trl c4646trr
noncomputable def c4646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c4646tl c4646tr
noncomputable def c4646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4646t⟩
theorem c4646tll_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646tll.values = true := by
  decide +kernel
theorem c4646tlr_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646tlr.values = true := by
  decide +kernel
theorem c4646tl_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c4646tll c4646tlr (by decide +kernel) c4646tll_closed c4646tlr_closed
theorem c4646trl_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646trl.values = true := by
  decide +kernel
theorem c4646trr_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646trr.values = true := by
  decide +kernel
theorem c4646tr_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c4646trl c4646trr (by decide +kernel) c4646trl_closed c4646trr_closed
theorem c4646t_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c4646tl c4646tr (by decide +kernel) c4646tl_closed c4646tr_closed
noncomputable def c4646 : VerifiedNonhalting4 := ⟨c4646M,
  GhostNGram.check_neverHalts c4646M c4646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4646t_closed)⟩
noncomputable def c4647M : Machine 4 := unpackMachine4 22883357277
noncomputable def c4647tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16637a58f0059800363c8b2237a58f26c88de963c9b0e00006022c8800363c0000000060005380001808b0e00006026c8800363c
noncomputable def c4647tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2cd837a5f15916000379d2cd8000de759160de97c5000037aca0400025eb2819b2297a58f0059a5e963c0000000ca04002800379d
noncomputable def c4647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2390323271228) c4647tll c4647tlr
noncomputable def c4647trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2cd8f4be299916006f8a62cd801be2999163d2f8a6000a0000e39916000038e2cd897a5f140028de97cd000a97a5f34b36000038e
noncomputable def c4647trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59bd2f4b3016601bd2ce2c8bd2f4b39b22f4bd2ce2c8806f4b3000af4be6b8000006f5970000f4bd65e6c8806f4b3
noncomputable def c4647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671545774) c4647trl c4647trr
noncomputable def c4647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1723932252101) c4647tl c4647tr
noncomputable def c4647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1e97806f4bd237a40018000), (unpackWindows 7 3 5 0x2ce6c8c5912cd8c8b00028000), c4647t⟩
theorem c4647tll_closed : every (GhostNGram.checkLocal c4647M c4647S 2) c4647tll.values = true := by
  decide +kernel
theorem c4647tlr_closed : every (GhostNGram.checkLocal c4647M c4647S 2) c4647tlr.values = true := by
  decide +kernel
theorem c4647tl_closed : every (GhostNGram.checkLocal c4647M c4647S 2) c4647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2390323271228) c4647tll c4647tlr (by decide +kernel) c4647tll_closed c4647tlr_closed
theorem c4647trl_closed : every (GhostNGram.checkLocal c4647M c4647S 2) c4647trl.values = true := by
  decide +kernel
theorem c4647trr_closed : every (GhostNGram.checkLocal c4647M c4647S 2) c4647trr.values = true := by
  decide +kernel
theorem c4647tr_closed : every (GhostNGram.checkLocal c4647M c4647S 2) c4647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671545774) c4647trl c4647trr (by decide +kernel) c4647trl_closed c4647trr_closed
theorem c4647t_closed : every (GhostNGram.checkLocal c4647M c4647S 2) c4647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1723932252101) c4647tl c4647tr (by decide +kernel) c4647tl_closed c4647tr_closed
noncomputable def c4647 : VerifiedNonhalting4 := ⟨c4647M,
  GhostNGram.check_neverHalts c4647M c4647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4647t_closed)⟩
noncomputable def c4648M : Machine 4 := unpackMachine4 23011357277
noncomputable def c4648tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb7800039a5000039bca040004d75695000a000e69405b800384c000000006000548000180bc1200006000000003281
noncomputable def c4648tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28e6badf0000bab4e0c0000073797016e01cd70c00034e73832de000012380028073bbe0000739ce0c00055a7383
noncomputable def c4648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c4648tl c4648tr
noncomputable def c4648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4d7500e6bab4735d5a769ce739c0018000), (unpackWindows 4 3 5 0x16e5bc00028000), c4648t⟩
theorem c4648tl_closed : every (GhostNGram.checkLocal c4648M c4648S 2) c4648tl.values = true := by
  decide +kernel
theorem c4648tr_closed : every (GhostNGram.checkLocal c4648M c4648S 2) c4648tr.values = true := by
  decide +kernel
theorem c4648t_closed : every (GhostNGram.checkLocal c4648M c4648S 2) c4648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c4648tl c4648tr (by decide +kernel) c4648tl_closed c4648tr_closed
noncomputable def c4648 : VerifiedNonhalting4 := ⟨c4648M,
  GhostNGram.check_neverHalts c4648M c4648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4648t_closed)⟩
noncomputable def c4649M : Machine 4 := unpackMachine4 21795357297
noncomputable def c4649tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x38b4a04000362d2810166d8b5d126b9b62d7440000000ca066b98003744016638b5d126b980001800000000060005380001800166000dd126b98e2d744
noncomputable def c4649tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb358e2d8cd5cd638b6334b3580038cd5cd6000e3340028e2d8cd9ae638d56e4059b6355b9016600256e66b980095b9016638d56e66b9b6355b9
noncomputable def c4649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103133) c4649tll c4649tlr
noncomputable def c4649trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb35c5b19d65cd716c6758002c5b19b62cd601c675973580719d62cd6000269973580009a62cd6d8b6335735b62d8cd000a0000e3800280719b6
noncomputable def c4649trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb3745b1ab75cdd16c6ade6b9c5b16af2cdc01c6add7370071ab7016601c5abe6b980716af5cdc000123c0000071697000116c5a5c059c5b16af
noncomputable def c4649tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770678195343) c4649trl c4649trr
noncomputable def c4649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727898317) c4649tl c4649tr
noncomputable def c4649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22d880716c5a38b40018000), (unpackWindows 6 3 5 0x26b980b35cd659ac0028000), c4649t⟩
theorem c4649tll_closed : every (GhostNGram.checkLocal c4649M c4649S 2) c4649tll.values = true := by
  decide +kernel
theorem c4649tlr_closed : every (GhostNGram.checkLocal c4649M c4649S 2) c4649tlr.values = true := by
  decide +kernel
theorem c4649tl_closed : every (GhostNGram.checkLocal c4649M c4649S 2) c4649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103133) c4649tll c4649tlr (by decide +kernel) c4649tll_closed c4649tlr_closed
theorem c4649trl_closed : every (GhostNGram.checkLocal c4649M c4649S 2) c4649trl.values = true := by
  decide +kernel
theorem c4649trr_closed : every (GhostNGram.checkLocal c4649M c4649S 2) c4649trr.values = true := by
  decide +kernel
theorem c4649tr_closed : every (GhostNGram.checkLocal c4649M c4649S 2) c4649tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770678195343) c4649trl c4649trr (by decide +kernel) c4649trl_closed c4649trr_closed
theorem c4649t_closed : every (GhostNGram.checkLocal c4649M c4649S 2) c4649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727898317) c4649tl c4649tr (by decide +kernel) c4649tl_closed c4649tr_closed
noncomputable def c4649 : VerifiedNonhalting4 := ⟨c4649M,
  GhostNGram.check_neverHalts c4649M c4649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4649t_closed)⟩
noncomputable def c4650M : Machine 4 := unpackMachine4 21795357337
noncomputable def c4650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c4650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcf3e33f8ffe33f4ffdff300f10fc4c3e
noncomputable def c4650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c4650tl c4650tr
noncomputable def c4650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4650t⟩
theorem c4650tl_closed : every (GhostNGram.checkLocal c4650M c4650S 1) c4650tl.values = true := by
  decide +kernel
theorem c4650tr_closed : every (GhostNGram.checkLocal c4650M c4650S 1) c4650tr.values = true := by
  decide +kernel
theorem c4650t_closed : every (GhostNGram.checkLocal c4650M c4650S 1) c4650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c4650tl c4650tr (by decide +kernel) c4650tl_closed c4650tr_closed
noncomputable def c4650 : VerifiedNonhalting4 := ⟨c4650M,
  GhostNGram.check_neverHalts c4650M c4650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4650t_closed)⟩
noncomputable def c4651M : Machine 4 := unpackMachine4 21795357357
noncomputable def c4651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c4651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfe3ff80ff3ff4c3e30f4f3d33f4f3e
noncomputable def c4651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4651tl c4651tr
noncomputable def c4651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4651t⟩
theorem c4651tl_closed : every (GhostNGram.checkLocal c4651M c4651S 1) c4651tl.values = true := by
  decide +kernel
theorem c4651tr_closed : every (GhostNGram.checkLocal c4651M c4651S 1) c4651tr.values = true := by
  decide +kernel
theorem c4651t_closed : every (GhostNGram.checkLocal c4651M c4651S 1) c4651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4651tl c4651tr (by decide +kernel) c4651tl_closed c4651tr_closed
noncomputable def c4651 : VerifiedNonhalting4 := ⟨c4651M,
  GhostNGram.check_neverHalts c4651M c4651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4651t_closed)⟩
noncomputable def c4652M : Machine 4 := unpackMachine4 21795357377
noncomputable def c4652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccfe3ff8c3e33f4ffd3cf80f1f333fccffc0030f0c3cf0f0303f1
noncomputable def c4652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4652t⟩
theorem c4652t_closed : every (GhostNGram.checkLocal c4652M c4652S 1) c4652t.values = true := by
  decide +kernel
noncomputable def c4652 : VerifiedNonhalting4 := ⟨c4652M,
  GhostNGram.check_neverHalts c4652M c4652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4652t_closed)⟩
noncomputable def c4653M : Machine 4 := unpackMachine4 21795357437
noncomputable def c4653tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbc6a35b62b2b1a80038acbc6a000e2b2b1a8d6d8ac01520000602358800038c00000000602b138000180bc4e0000600b78800038c
noncomputable def c4653tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x39bca0405b8d6d8cc016ed5b633000000032818d62b6aead0b78adabab4bc6ad5b62b2358806bab42de201aead005b80038cc
noncomputable def c4653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962107062444) c4653tll c4653tlr
noncomputable def c4653trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001238b78b56d5d5000a35b6774002b56d9dd8d6235b5754b788d6d5d58d62000d674b78800359d000a000e696358b56d5d5
noncomputable def c4653trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5badab6c7016e01adb1eb1aadab6c7bc6ab6adb1eb1a806b6c7000ab6ceef800000737970000b6cde5ef1a806b6c7
noncomputable def c4653tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671562686) c4653trl c4653trr
noncomputable def c4653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57078401) c4653tl c4653tr
noncomputable def c4653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5b6601cdab68d6d5b5601ac0018000), (unpackWindows 7 3 5 0x2def1ad6352de31ac40028000), c4653t⟩
theorem c4653tll_closed : every (GhostNGram.checkLocal c4653M c4653S 2) c4653tll.values = true := by
  decide +kernel
theorem c4653tlr_closed : every (GhostNGram.checkLocal c4653M c4653S 2) c4653tlr.values = true := by
  decide +kernel
theorem c4653tl_closed : every (GhostNGram.checkLocal c4653M c4653S 2) c4653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962107062444) c4653tll c4653tlr (by decide +kernel) c4653tll_closed c4653tlr_closed
theorem c4653trl_closed : every (GhostNGram.checkLocal c4653M c4653S 2) c4653trl.values = true := by
  decide +kernel
theorem c4653trr_closed : every (GhostNGram.checkLocal c4653M c4653S 2) c4653trr.values = true := by
  decide +kernel
theorem c4653tr_closed : every (GhostNGram.checkLocal c4653M c4653S 2) c4653tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671562686) c4653trl c4653trr (by decide +kernel) c4653trl_closed c4653trr_closed
theorem c4653t_closed : every (GhostNGram.checkLocal c4653M c4653S 2) c4653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57078401) c4653tl c4653tr (by decide +kernel) c4653tl_closed c4653tr_closed
noncomputable def c4653 : VerifiedNonhalting4 := ⟨c4653M,
  GhostNGram.check_neverHalts c4653M c4653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4653t_closed)⟩
noncomputable def c4654M : Machine 4 := unpackMachine4 21795357457
noncomputable def c4654tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fd0cff40ff1fc0f430fd3cff0fffc000c0f0303c3f000f1
noncomputable def c4654tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc03ff3cffc0fff0cff83ffe0fff7fffd0c0f8f0ff
noncomputable def c4654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c4654tl c4654tr
noncomputable def c4654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4654t⟩
theorem c4654tl_closed : every (GhostNGram.checkLocal c4654M c4654S 2) c4654tl.values = true := by
  decide +kernel
theorem c4654tr_closed : every (GhostNGram.checkLocal c4654M c4654S 2) c4654tr.values = true := by
  decide +kernel
theorem c4654t_closed : every (GhostNGram.checkLocal c4654M c4654S 2) c4654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c4654tl c4654tr (by decide +kernel) c4654tl_closed c4654tr_closed
noncomputable def c4654 : VerifiedNonhalting4 := ⟨c4654M,
  GhostNGram.check_neverHalts c4654M c4654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4654t_closed)⟩
noncomputable def c4655M : Machine 4 := unpackMachine4 21795357477
noncomputable def c4655tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22d8a5e96bc016237a5af22d88de96bc016297a5af005880036bc0000000060005380001808b4e00006022d880036bc
noncomputable def c4655tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6c5a37a5f140028de97c52c5a37a5f14b16800379d000037aca0400025eb281000a000de75b16800379d
noncomputable def c4655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c4655tll c4655tlr
noncomputable def c4655trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c5af4be298b16806f8a66c5a01be298b16800038e2c5a97a5f15b16a5e97c5000a0000e39b16800038e
noncomputable def c4655trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8b62f4bd2de2d8806f4b70162f4bd2dc0003d2f597000a01be2b8002bd2f8ae000001bd65c058806f4b7
noncomputable def c4655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861529827494) c4655trl c4655trr
noncomputable def c4655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 710842309) c4655tl c4655tr
noncomputable def c4655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1e97806f4bd237a40018000), (unpackWindows 6 3 5 0x22d880b16c5a58b40028000), c4655t⟩
theorem c4655tll_closed : every (GhostNGram.checkLocal c4655M c4655S 2) c4655tll.values = true := by
  decide +kernel
theorem c4655tlr_closed : every (GhostNGram.checkLocal c4655M c4655S 2) c4655tlr.values = true := by
  decide +kernel
theorem c4655tl_closed : every (GhostNGram.checkLocal c4655M c4655S 2) c4655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c4655tll c4655tlr (by decide +kernel) c4655tll_closed c4655tlr_closed
theorem c4655trl_closed : every (GhostNGram.checkLocal c4655M c4655S 2) c4655trl.values = true := by
  decide +kernel
theorem c4655trr_closed : every (GhostNGram.checkLocal c4655M c4655S 2) c4655trr.values = true := by
  decide +kernel
theorem c4655tr_closed : every (GhostNGram.checkLocal c4655M c4655S 2) c4655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861529827494) c4655trl c4655trr (by decide +kernel) c4655trl_closed c4655trr_closed
theorem c4655t_closed : every (GhostNGram.checkLocal c4655M c4655S 2) c4655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 710842309) c4655tl c4655tr (by decide +kernel) c4655tl_closed c4655tr_closed
noncomputable def c4655 : VerifiedNonhalting4 := ⟨c4655M,
  GhostNGram.check_neverHalts c4655M c4655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4655t_closed)⟩
noncomputable def c4656M : Machine 4 := unpackMachine4 21923357497
noncomputable def c4656tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff40ffd0c3f4f0fd00ff4fffc003c4f0fc000c0f0303cff00ff1
noncomputable def c4656tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffffffc03ff0cffff3ff03f0ff03f0c0f833fe0fffbf0ff
noncomputable def c4656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c4656tl c4656tr
noncomputable def c4656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4656t⟩
theorem c4656tl_closed : every (GhostNGram.checkLocal c4656M c4656S 2) c4656tl.values = true := by
  decide +kernel
theorem c4656tr_closed : every (GhostNGram.checkLocal c4656M c4656S 2) c4656tr.values = true := by
  decide +kernel
theorem c4656t_closed : every (GhostNGram.checkLocal c4656M c4656S 2) c4656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c4656tl c4656tr (by decide +kernel) c4656tl_closed c4656tr_closed
noncomputable def c4656 : VerifiedNonhalting4 := ⟨c4656M,
  GhostNGram.check_neverHalts c4656M c4656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4656t_closed)⟩
noncomputable def c4657M : Machine 4 := unpackMachine4 21987357497
noncomputable def c4657tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff0f3fc0fff0f0fc000c0f0300c3f033fc
noncomputable def c4657tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff40ffd0fff433fd03fc430fd3c3f4f3fd
noncomputable def c4657tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c4657tll c4657tlr
noncomputable def c4657trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fcf03ffc0fc3ffe00ff833fe03ff80fc3
noncomputable def c4657trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3ff00ffc33ff3cffc0fff
noncomputable def c4657tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c4657trl c4657trr
noncomputable def c4657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c4657tl c4657tr
noncomputable def c4657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4657t⟩
theorem c4657tll_closed : every (GhostNGram.checkLocal c4657M c4657S 2) c4657tll.values = true := by
  decide +kernel
theorem c4657tlr_closed : every (GhostNGram.checkLocal c4657M c4657S 2) c4657tlr.values = true := by
  decide +kernel
theorem c4657tl_closed : every (GhostNGram.checkLocal c4657M c4657S 2) c4657tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c4657tll c4657tlr (by decide +kernel) c4657tll_closed c4657tlr_closed
theorem c4657trl_closed : every (GhostNGram.checkLocal c4657M c4657S 2) c4657trl.values = true := by
  decide +kernel
theorem c4657trr_closed : every (GhostNGram.checkLocal c4657M c4657S 2) c4657trr.values = true := by
  decide +kernel
theorem c4657tr_closed : every (GhostNGram.checkLocal c4657M c4657S 2) c4657tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c4657trl c4657trr (by decide +kernel) c4657trl_closed c4657trr_closed
theorem c4657t_closed : every (GhostNGram.checkLocal c4657M c4657S 2) c4657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c4657tl c4657tr (by decide +kernel) c4657tl_closed c4657tr_closed
noncomputable def c4657 : VerifiedNonhalting4 := ⟨c4657M,
  GhostNGram.check_neverHalts c4657M c4657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4657t_closed)⟩
noncomputable def c4658M : Machine 4 := unpackMachine4 22563357497
noncomputable def c4658tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffd0fff433fd0c3f4f0fd3cff4fffc003c4f0fc000c0f0303cff00ff1
noncomputable def c4658tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffffffff0cffff3ff03ffff03ffc3fc3ffe0c0f833fe03fcc03ff
noncomputable def c4658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c4658tl c4658tr
noncomputable def c4658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4658t⟩
theorem c4658tl_closed : every (GhostNGram.checkLocal c4658M c4658S 2) c4658tl.values = true := by
  decide +kernel
theorem c4658tr_closed : every (GhostNGram.checkLocal c4658M c4658S 2) c4658tr.values = true := by
  decide +kernel
theorem c4658t_closed : every (GhostNGram.checkLocal c4658M c4658S 2) c4658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c4658tl c4658tr (by decide +kernel) c4658tl_closed c4658tr_closed
noncomputable def c4658 : VerifiedNonhalting4 := ⟨c4658M,
  GhostNGram.check_neverHalts c4658M c4658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4658t_closed)⟩
noncomputable def c4659M : Machine 4 := unpackMachine4 22627357497
noncomputable def c4659tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fd03ff40ff10c3f4f0fd3cff0fffc000c0f0303c3f000f1
noncomputable def c4659tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffffffc03ff0cffff3ff03fcff03f0c0f833fe0fffbf0ff
noncomputable def c4659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c4659tl c4659tr
noncomputable def c4659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4659t⟩
theorem c4659tl_closed : every (GhostNGram.checkLocal c4659M c4659S 2) c4659tl.values = true := by
  decide +kernel
theorem c4659tr_closed : every (GhostNGram.checkLocal c4659M c4659S 2) c4659tr.values = true := by
  decide +kernel
theorem c4659t_closed : every (GhostNGram.checkLocal c4659M c4659S 2) c4659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c4659tl c4659tr (by decide +kernel) c4659tl_closed c4659tr_closed
noncomputable def c4659 : VerifiedNonhalting4 := ⟨c4659M,
  GhostNGram.check_neverHalts c4659M c4659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4659t_closed)⟩
noncomputable def c4660M : Machine 4 := unpackMachine4 21795357537
noncomputable def c4660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccfe3ff8cfd03c43f130f8ffcf3f03fcf0f0030f0c03f033f3ffc
noncomputable def c4660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4660t⟩
theorem c4660t_closed : every (GhostNGram.checkLocal c4660M c4660S 1) c4660t.values = true := by
  decide +kernel
noncomputable def c4660 : VerifiedNonhalting4 := ⟨c4660M,
  GhostNGram.check_neverHalts c4660M c4660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4660t_closed)⟩
noncomputable def c4661M : Machine 4 := unpackMachine4 21795357557
noncomputable def c4661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0ffcc3e33f4ffd33fbffc03c7c3c00c3c30f3f03f1
noncomputable def c4661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4661t⟩
theorem c4661t_closed : every (GhostNGram.checkLocal c4661M c4661S 1) c4661t.values = true := by
  decide +kernel
noncomputable def c4661 : VerifiedNonhalting4 := ⟨c4661M,
  GhostNGram.check_neverHalts c4661M c4661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4661t_closed)⟩
noncomputable def c4662M : Machine 4 := unpackMachine4 21795357577
noncomputable def c4662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83ff33f4c3e33fbffc03c7c3c00c3c30f3f03f1
noncomputable def c4662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4662t⟩
theorem c4662t_closed : every (GhostNGram.checkLocal c4662M c4662S 1) c4662t.values = true := by
  decide +kernel
noncomputable def c4662 : VerifiedNonhalting4 := ⟨c4662M,
  GhostNGram.check_neverHalts c4662M c4662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4662t_closed)⟩
noncomputable def c4663M : Machine 4 := unpackMachine4 23075517237
noncomputable def c4663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfd0f08c3e03303cc00c3c3000300f1
noncomputable def c4663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4663t⟩
theorem c4663t_closed : every (GhostNGram.checkLocal c4663M c4663S 1) c4663t.values = true := by
  decide +kernel
noncomputable def c4663 : VerifiedNonhalting4 := ⟨c4663M,
  GhostNGram.check_neverHalts c4663M c4663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4663t_closed)⟩
noncomputable def c4664M : Machine 4 := unpackMachine4 23075517277
noncomputable def c4664tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f730fd003c700f1303c403ccc0f30f030000c300300c030c3cc
noncomputable def c4664tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ffcc3ff003fb00fe00fff3fc20c0f8cfc203f0b0fc20ff0b303e
noncomputable def c4664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c4664tl c4664tr
noncomputable def c4664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c4664t⟩
theorem c4664tl_closed : every (GhostNGram.checkLocal c4664M c4664S 2) c4664tl.values = true := by
  decide +kernel
theorem c4664tr_closed : every (GhostNGram.checkLocal c4664M c4664S 2) c4664tr.values = true := by
  decide +kernel
theorem c4664t_closed : every (GhostNGram.checkLocal c4664M c4664S 2) c4664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c4664tl c4664tr (by decide +kernel) c4664tl_closed c4664tr_closed
noncomputable def c4664 : VerifiedNonhalting4 := ⟨c4664M,
  GhostNGram.check_neverHalts c4664M c4664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4664t_closed)⟩
noncomputable def c4665M : Machine 4 := unpackMachine4 23075517337
noncomputable def c4665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30f8f3e3ff40f133f43c20333cf0ffc033000c3c30fcc03cc
noncomputable def c4665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4665t⟩
theorem c4665t_closed : every (GhostNGram.checkLocal c4665M c4665S 1) c4665t.values = true := by
  decide +kernel
noncomputable def c4665 : VerifiedNonhalting4 := ⟨c4665M,
  GhostNGram.check_neverHalts c4665M c4665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4665t_closed)⟩
noncomputable def c4666M : Machine 4 := unpackMachine4 23075517377
noncomputable def c4666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccff33c0c0333cccf3c03f000c3c3003c3ff0
noncomputable def c4666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcf3e33f8ffe0c083c20fc4cfd3ff4c3e
noncomputable def c4666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4666tl c4666tr
noncomputable def c4666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4666t⟩
theorem c4666tl_closed : every (GhostNGram.checkLocal c4666M c4666S 1) c4666tl.values = true := by
  decide +kernel
theorem c4666tr_closed : every (GhostNGram.checkLocal c4666M c4666S 1) c4666tr.values = true := by
  decide +kernel
theorem c4666t_closed : every (GhostNGram.checkLocal c4666M c4666S 1) c4666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4666tl c4666tr (by decide +kernel) c4666tl_closed c4666tr_closed
noncomputable def c4666 : VerifiedNonhalting4 := ⟨c4666M,
  GhostNGram.check_neverHalts c4666M c4666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4666t_closed)⟩
noncomputable def c4667M : Machine 4 := unpackMachine4 23075517437
noncomputable def c4667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c4667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff30f83fe33f7cfd0f08ffe
noncomputable def c4667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4667tl c4667tr
noncomputable def c4667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4667t⟩
theorem c4667tl_closed : every (GhostNGram.checkLocal c4667M c4667S 1) c4667tl.values = true := by
  decide +kernel
theorem c4667tr_closed : every (GhostNGram.checkLocal c4667M c4667S 1) c4667tr.values = true := by
  decide +kernel
theorem c4667t_closed : every (GhostNGram.checkLocal c4667M c4667S 1) c4667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4667tl c4667tr (by decide +kernel) c4667tl_closed c4667tr_closed
noncomputable def c4667 : VerifiedNonhalting4 := ⟨c4667M,
  GhostNGram.check_neverHalts c4667M c4667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4667t_closed)⟩
noncomputable def c4668M : Machine 4 := unpackMachine4 23075517457
noncomputable def c4668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3ff43c230f80f130f40fc00c3c300ff0cfd
noncomputable def c4668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4668t⟩
theorem c4668t_closed : every (GhostNGram.checkLocal c4668M c4668S 1) c4668t.values = true := by
  decide +kernel
noncomputable def c4668 : VerifiedNonhalting4 := ⟨c4668M,
  GhostNGram.check_neverHalts c4668M c4668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4668t_closed)⟩
noncomputable def c4669M : Machine 4 := unpackMachine4 23075517477
noncomputable def c4669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf1f3c7ffc0ff0ffc03c40fc33f3c3000c3030f0f3cfc
noncomputable def c4669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffffe0ff8ffe0fffc3e33f83c2f3f7c0230fbcfe
noncomputable def c4669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4669tl c4669tr
noncomputable def c4669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4669t⟩
theorem c4669tl_closed : every (GhostNGram.checkLocal c4669M c4669S 1) c4669tl.values = true := by
  decide +kernel
theorem c4669tr_closed : every (GhostNGram.checkLocal c4669M c4669S 1) c4669tr.values = true := by
  decide +kernel
theorem c4669t_closed : every (GhostNGram.checkLocal c4669M c4669S 1) c4669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4669tl c4669tr (by decide +kernel) c4669tl_closed c4669tr_closed
noncomputable def c4669 : VerifiedNonhalting4 := ⟨c4669M,
  GhostNGram.check_neverHalts c4669M c4669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4669t_closed)⟩
noncomputable def c4670M : Machine 4 := unpackMachine4 23075517537
noncomputable def c4670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c300fc00fc
noncomputable def c4670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff83c203c43f133f4c3e
noncomputable def c4670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4670tl c4670tr
noncomputable def c4670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4670t⟩
theorem c4670tl_closed : every (GhostNGram.checkLocal c4670M c4670S 1) c4670tl.values = true := by
  decide +kernel
theorem c4670tr_closed : every (GhostNGram.checkLocal c4670M c4670S 1) c4670tr.values = true := by
  decide +kernel
theorem c4670t_closed : every (GhostNGram.checkLocal c4670M c4670S 1) c4670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4670tl c4670tr (by decide +kernel) c4670tl_closed c4670tr_closed
noncomputable def c4670 : VerifiedNonhalting4 := ⟨c4670M,
  GhostNGram.check_neverHalts c4670M c4670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4670t_closed)⟩
noncomputable def c4671M : Machine 4 := unpackMachine4 23075517557
noncomputable def c4671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccfe3ff83c233f4ffd30f80f10ff3ffc03f0030f0c3c3cf3f03f1
noncomputable def c4671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4671t⟩
theorem c4671t_closed : every (GhostNGram.checkLocal c4671M c4671S 1) c4671t.values = true := by
  decide +kernel
noncomputable def c4671 : VerifiedNonhalting4 := ⟨c4671M,
  GhostNGram.check_neverHalts c4671M c4671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4671t_closed)⟩
noncomputable def c4672M : Machine 4 := unpackMachine4 23075517577
noncomputable def c4672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f43c230f83fc00c3c3003f00f1
noncomputable def c4672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4672t⟩
theorem c4672t_closed : every (GhostNGram.checkLocal c4672M c4672S 1) c4672t.values = true := by
  decide +kernel
noncomputable def c4672 : VerifiedNonhalting4 := ⟨c4672M,
  GhostNGram.check_neverHalts c4672M c4672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4672t_closed)⟩
noncomputable def c4673M : Machine 4 := unpackMachine4 23203677217
noncomputable def c4673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c230f83c303f4cfd00c3c3003c43fd
noncomputable def c4673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4673t⟩
theorem c4673t_closed : every (GhostNGram.checkLocal c4673M c4673S 1) c4673t.values = true := by
  decide +kernel
noncomputable def c4673 : VerifiedNonhalting4 := ⟨c4673M,
  GhostNGram.check_neverHalts c4673M c4673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4673t_closed)⟩
noncomputable def c4674M : Machine 4 := unpackMachine4 23331677217
noncomputable def c4674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3c230f83c303f4cfd00c3c3003c43fd
noncomputable def c4674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4674t⟩
theorem c4674t_closed : every (GhostNGram.checkLocal c4674M c4674S 1) c4674t.values = true := by
  decide +kernel
noncomputable def c4674 : VerifiedNonhalting4 := ⟨c4674M,
  GhostNGram.check_neverHalts c4674M c4674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4674t_closed)⟩
noncomputable def c4675M : Machine 4 := unpackMachine4 23459677217
noncomputable def c4675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3e0f0c3c20ff4ffd30f80fdffc00f1fcc0030f0c0330f3c0cfd
noncomputable def c4675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4675t⟩
theorem c4675t_closed : every (GhostNGram.checkLocal c4675M c4675S 1) c4675t.values = true := by
  decide +kernel
noncomputable def c4675 : VerifiedNonhalting4 := ⟨c4675M,
  GhostNGram.check_neverHalts c4675M c4675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4675t_closed)⟩
noncomputable def c4676M : Machine 4 := unpackMachine4 23523677217
noncomputable def c4676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f733dc0f433d03f7ff00cc7f3000c3c30f3c00f1
noncomputable def c4676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0c3ff030ccc30f0cfc230f8cc2cff4ffd0f08f3e
noncomputable def c4676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4676tl c4676tr
noncomputable def c4676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4676t⟩
theorem c4676tl_closed : every (GhostNGram.checkLocal c4676M c4676S 1) c4676tl.values = true := by
  decide +kernel
theorem c4676tr_closed : every (GhostNGram.checkLocal c4676M c4676S 1) c4676tr.values = true := by
  decide +kernel
theorem c4676t_closed : every (GhostNGram.checkLocal c4676M c4676S 1) c4676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4676tl c4676tr (by decide +kernel) c4676tl_closed c4676tr_closed
noncomputable def c4676 : VerifiedNonhalting4 := ⟨c4676M,
  GhostNGram.check_neverHalts c4676M c4676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4676t_closed)⟩
noncomputable def c4677M : Machine 4 := unpackMachine4 23651677217
noncomputable def c4677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f103f7cf000c3c30fcc3ff0
noncomputable def c4677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3030f0cf3e3ff43c230f8003
noncomputable def c4677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4677tl c4677tr
noncomputable def c4677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4677t⟩
theorem c4677tl_closed : every (GhostNGram.checkLocal c4677M c4677S 1) c4677tl.values = true := by
  decide +kernel
theorem c4677tr_closed : every (GhostNGram.checkLocal c4677M c4677S 1) c4677tr.values = true := by
  decide +kernel
theorem c4677t_closed : every (GhostNGram.checkLocal c4677M c4677S 1) c4677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4677tl c4677tr (by decide +kernel) c4677tl_closed c4677tr_closed
noncomputable def c4677 : VerifiedNonhalting4 := ⟨c4677M,
  GhostNGram.check_neverHalts c4677M c4677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4677t_closed)⟩
noncomputable def c4678M : Machine 4 := unpackMachine4 23843677217
noncomputable def c4678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30ffcffd0f08c3e03f4cfd00c3c3003c43fd
noncomputable def c4678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4678t⟩
theorem c4678t_closed : every (GhostNGram.checkLocal c4678M c4678S 1) c4678t.values = true := by
  decide +kernel
noncomputable def c4678 : VerifiedNonhalting4 := ⟨c4678M,
  GhostNGram.check_neverHalts c4678M c4678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4678t_closed)⟩
noncomputable def c4679M : Machine 4 := unpackMachine4 24227677217
noncomputable def c4679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c230f83f303f4cfd00c3c3003c43fd
noncomputable def c4679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4679t⟩
theorem c4679t_closed : every (GhostNGram.checkLocal c4679M c4679S 1) c4679t.values = true := by
  decide +kernel
noncomputable def c4679 : VerifiedNonhalting4 := ⟨c4679M,
  GhostNGram.check_neverHalts c4679M c4679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4679t_closed)⟩
noncomputable def c4680M : Machine 4 := unpackMachine4 24291677217
noncomputable def c4680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c230f83f303f4cfd00c3c3003c43fd
noncomputable def c4680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4680t⟩
theorem c4680t_closed : every (GhostNGram.checkLocal c4680M c4680S 1) c4680t.values = true := by
  decide +kernel
noncomputable def c4680 : VerifiedNonhalting4 := ⟨c4680M,
  GhostNGram.check_neverHalts c4680M c4680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4680t_closed)⟩
noncomputable def c4681M : Machine 4 := unpackMachine4 23075837237
noncomputable def c4681tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc30300ccc33000c00c3030f0c300c
noncomputable def c4681tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7fcc0f333cc3f300f1
noncomputable def c4681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c4681tll c4681tlr
noncomputable def c4681trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8c3ef0f8fc2f3f43c2cf0bfc2
noncomputable def c4681trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffffe0ffb3fe3ff83ff
noncomputable def c4681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c4681trl c4681trr
noncomputable def c4681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4681tl c4681tr
noncomputable def c4681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4681t⟩
theorem c4681tll_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681tll.values = true := by
  decide +kernel
theorem c4681tlr_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681tlr.values = true := by
  decide +kernel
theorem c4681tl_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c4681tll c4681tlr (by decide +kernel) c4681tll_closed c4681tlr_closed
theorem c4681trl_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681trl.values = true := by
  decide +kernel
theorem c4681trr_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681trr.values = true := by
  decide +kernel
theorem c4681tr_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c4681trl c4681trr (by decide +kernel) c4681trl_closed c4681trr_closed
theorem c4681t_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4681tl c4681tr (by decide +kernel) c4681tl_closed c4681tr_closed
noncomputable def c4681 : VerifiedNonhalting4 := ⟨c4681M,
  GhostNGram.check_neverHalts c4681M c4681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4681t_closed)⟩
noncomputable def c4682M : Machine 4 := unpackMachine4 23075837337
noncomputable def c4682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330c0c0c30f0cf3c3ff000c3c30fcc000c
noncomputable def c4682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3cf80fe0ff83c203c4cfd3ff4c3e
noncomputable def c4682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c4682tl c4682tr
noncomputable def c4682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4682t⟩
theorem c4682tl_closed : every (GhostNGram.checkLocal c4682M c4682S 1) c4682tl.values = true := by
  decide +kernel
theorem c4682tr_closed : every (GhostNGram.checkLocal c4682M c4682S 1) c4682tr.values = true := by
  decide +kernel
theorem c4682t_closed : every (GhostNGram.checkLocal c4682M c4682S 1) c4682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c4682tl c4682tr (by decide +kernel) c4682tl_closed c4682tr_closed
noncomputable def c4682 : VerifiedNonhalting4 := ⟨c4682M,
  GhostNGram.check_neverHalts c4682M c4682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4682t_closed)⟩
noncomputable def c4683M : Machine 4 := unpackMachine4 23075837437
noncomputable def c4683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c4683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fe0f08c3e03f8ffe
noncomputable def c4683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4683tl c4683tr
noncomputable def c4683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4683t⟩
theorem c4683tl_closed : every (GhostNGram.checkLocal c4683M c4683S 1) c4683tl.values = true := by
  decide +kernel
theorem c4683tr_closed : every (GhostNGram.checkLocal c4683M c4683S 1) c4683tr.values = true := by
  decide +kernel
theorem c4683t_closed : every (GhostNGram.checkLocal c4683M c4683S 1) c4683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4683tl c4683tr (by decide +kernel) c4683tl_closed c4683tr_closed
noncomputable def c4683 : VerifiedNonhalting4 := ⟨c4683M,
  GhostNGram.check_neverHalts c4683M c4683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4683t_closed)⟩
noncomputable def c4684M : Machine 4 := unpackMachine4 23075837457
noncomputable def c4684tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ffcfff0cfc00c3c3030f3cfc
noncomputable def c4684tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008002c00bcfdc3c7c3d33f7ffd
noncomputable def c4684tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4684tll c4684tlr
noncomputable def c4684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcfffff8cff0fff3fec3f83fe30fb3c23f0bfc203f8ffe
noncomputable def c4684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c4684tl c4684tr
noncomputable def c4684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4684t⟩
theorem c4684tll_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684tll.values = true := by
  decide +kernel
theorem c4684tlr_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684tlr.values = true := by
  decide +kernel
theorem c4684tl_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4684tll c4684tlr (by decide +kernel) c4684tll_closed c4684tlr_closed
theorem c4684tr_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684tr.values = true := by
  decide +kernel
theorem c4684t_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c4684tl c4684tr (by decide +kernel) c4684tl_closed c4684tr_closed
noncomputable def c4684 : VerifiedNonhalting4 := ⟨c4684M,
  GhostNGram.check_neverHalts c4684M c4684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4684t_closed)⟩
noncomputable def c4685M : Machine 4 := unpackMachine4 23075837477
noncomputable def c4685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0b002f00bcfdc3c4cfd000bffcf3f0ffcf0f0030f0c0c3c33f00f1
noncomputable def c4685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffffffb3fe3ff83fff3f80fec3f8c3e3f0bfc2f0f83fe
noncomputable def c4685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c4685tl c4685tr
noncomputable def c4685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4685t⟩
theorem c4685tl_closed : every (GhostNGram.checkLocal c4685M c4685S 1) c4685tl.values = true := by
  decide +kernel
theorem c4685tr_closed : every (GhostNGram.checkLocal c4685M c4685S 1) c4685tr.values = true := by
  decide +kernel
theorem c4685t_closed : every (GhostNGram.checkLocal c4685M c4685S 1) c4685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c4685tl c4685tr (by decide +kernel) c4685tl_closed c4685tr_closed
noncomputable def c4685 : VerifiedNonhalting4 := ⟨c4685M,
  GhostNGram.check_neverHalts c4685M c4685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4685t_closed)⟩
noncomputable def c4686M : Machine 4 := unpackMachine4 23075837537
noncomputable def c4686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c4686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfe0ff8ffe0f08c3e03c43f133f40fe
noncomputable def c4686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4686tl c4686tr
noncomputable def c4686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4686t⟩
theorem c4686tl_closed : every (GhostNGram.checkLocal c4686M c4686S 1) c4686tl.values = true := by
  decide +kernel
theorem c4686tr_closed : every (GhostNGram.checkLocal c4686M c4686S 1) c4686tr.values = true := by
  decide +kernel
theorem c4686t_closed : every (GhostNGram.checkLocal c4686M c4686S 1) c4686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4686tl c4686tr (by decide +kernel) c4686tl_closed c4686tr_closed
noncomputable def c4686 : VerifiedNonhalting4 := ⟨c4686M,
  GhostNGram.check_neverHalts c4686M c4686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4686t_closed)⟩
noncomputable def c4687M : Machine 4 := unpackMachine4 23075837577
noncomputable def c4687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83ff0f08c3e03f8ffc03c4c3c00c3c3033f0cfd
noncomputable def c4687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4687t⟩
theorem c4687t_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687t.values = true := by
  decide +kernel
noncomputable def c4687 : VerifiedNonhalting4 := ⟨c4687M,
  GhostNGram.check_neverHalts c4687M c4687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4687t_closed)⟩
noncomputable def c4688M : Machine 4 := unpackMachine4 23075837597
noncomputable def c4688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0fe0f08c3e0ff8ffc03c4c3c00c3c3033f0cfd
noncomputable def c4688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4688t⟩
theorem c4688t_closed : every (GhostNGram.checkLocal c4688M c4688S 1) c4688t.values = true := by
  decide +kernel
noncomputable def c4688 : VerifiedNonhalting4 := ⟨c4688M,
  GhostNGram.check_neverHalts c4688M c4688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4688t_closed)⟩
noncomputable def c4689M : Machine 4 := unpackMachine4 23075997217
noncomputable def c4689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e03fccfd00c3c3003c43c2
noncomputable def c4689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4689t⟩
theorem c4689t_closed : every (GhostNGram.checkLocal c4689M c4689S 1) c4689t.values = true := by
  decide +kernel
noncomputable def c4689 : VerifiedNonhalting4 := ⟨c4689M,
  GhostNGram.check_neverHalts c4689M c4689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4689t_closed)⟩
noncomputable def c4690M : Machine 4 := unpackMachine4 23076317217
noncomputable def c4690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0ffc3c233f4ffd30fbcf0ffc033000c3c30fcc00f1
noncomputable def c4690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4690t⟩
theorem c4690t_closed : every (GhostNGram.checkLocal c4690M c4690S 1) c4690t.values = true := by
  decide +kernel
noncomputable def c4690 : VerifiedNonhalting4 := ⟨c4690M,
  GhostNGram.check_neverHalts c4690M c4690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4690t_closed)⟩
noncomputable def c4691M : Machine 4 := unpackMachine4 23204477217
noncomputable def c4691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0cc40f100f7cf000c3c30fcc3ff0
noncomputable def c4691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3e030cfc23ff4cc20f08c3e
noncomputable def c4691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4691tl c4691tr
noncomputable def c4691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4691t⟩
theorem c4691tl_closed : every (GhostNGram.checkLocal c4691M c4691S 1) c4691tl.values = true := by
  decide +kernel
theorem c4691tr_closed : every (GhostNGram.checkLocal c4691M c4691S 1) c4691tr.values = true := by
  decide +kernel
theorem c4691t_closed : every (GhostNGram.checkLocal c4691M c4691S 1) c4691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4691tl c4691tr (by decide +kernel) c4691tl_closed c4691tr_closed
noncomputable def c4691 : VerifiedNonhalting4 := ⟨c4691M,
  GhostNGram.check_neverHalts c4691M c4691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4691t_closed)⟩
noncomputable def c4692M : Machine 4 := unpackMachine4 23332477217
noncomputable def c4692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40f10cf4cfdf3c3ff000c3c30fcc0331
noncomputable def c4692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff030c03f0cfcc3e33083c23f08f3e
noncomputable def c4692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c4692tl c4692tr
noncomputable def c4692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4692t⟩
theorem c4692tl_closed : every (GhostNGram.checkLocal c4692M c4692S 1) c4692tl.values = true := by
  decide +kernel
theorem c4692tr_closed : every (GhostNGram.checkLocal c4692M c4692S 1) c4692tr.values = true := by
  decide +kernel
theorem c4692t_closed : every (GhostNGram.checkLocal c4692M c4692S 1) c4692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c4692tl c4692tr (by decide +kernel) c4692tl_closed c4692tr_closed
noncomputable def c4692 : VerifiedNonhalting4 := ⟨c4692M,
  GhostNGram.check_neverHalts c4692M c4692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4692t_closed)⟩
noncomputable def c4693M : Machine 4 := unpackMachine4 23460477217
noncomputable def c4693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33dffc033103c7f3000c3c300cc3cf0
noncomputable def c4693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3e030cfc23ff4cc20f08c3e
noncomputable def c4693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4693tl c4693tr
noncomputable def c4693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4693t⟩
theorem c4693tl_closed : every (GhostNGram.checkLocal c4693M c4693S 1) c4693tl.values = true := by
  decide +kernel
theorem c4693tr_closed : every (GhostNGram.checkLocal c4693M c4693S 1) c4693tr.values = true := by
  decide +kernel
theorem c4693t_closed : every (GhostNGram.checkLocal c4693M c4693S 1) c4693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4693tl c4693tr (by decide +kernel) c4693tl_closed c4693tr_closed
noncomputable def c4693 : VerifiedNonhalting4 := ⟨c4693M,
  GhostNGram.check_neverHalts c4693M c4693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4693t_closed)⟩
noncomputable def c4694M : Machine 4 := unpackMachine4 23524477217
noncomputable def c4694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433103c7cf000c3c30fcc3ff0
noncomputable def c4694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3e030cfc23ff4cc20f08c3e
noncomputable def c4694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4694tl c4694tr
noncomputable def c4694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4694t⟩
theorem c4694tl_closed : every (GhostNGram.checkLocal c4694M c4694S 1) c4694tl.values = true := by
  decide +kernel
theorem c4694tr_closed : every (GhostNGram.checkLocal c4694M c4694S 1) c4694tr.values = true := by
  decide +kernel
theorem c4694t_closed : every (GhostNGram.checkLocal c4694M c4694S 1) c4694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4694tl c4694tr (by decide +kernel) c4694tl_closed c4694tr_closed
noncomputable def c4694 : VerifiedNonhalting4 := ⟨c4694M,
  GhostNGram.check_neverHalts c4694M c4694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4694t_closed)⟩
noncomputable def c4695M : Machine 4 := unpackMachine4 23588477217
noncomputable def c4695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d33f433103c403df3c3ff000c3c30fcc0031
noncomputable def c4695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e3cf80c333083c230083023c08fc2
noncomputable def c4695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4695tl c4695tr
noncomputable def c4695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4695t⟩
theorem c4695tl_closed : every (GhostNGram.checkLocal c4695M c4695S 1) c4695tl.values = true := by
  decide +kernel
theorem c4695tr_closed : every (GhostNGram.checkLocal c4695M c4695S 1) c4695tr.values = true := by
  decide +kernel
theorem c4695t_closed : every (GhostNGram.checkLocal c4695M c4695S 1) c4695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4695tl c4695tr (by decide +kernel) c4695tl_closed c4695tr_closed
noncomputable def c4695 : VerifiedNonhalting4 := ⟨c4695M,
  GhostNGram.check_neverHalts c4695M c4695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4695t_closed)⟩
noncomputable def c4696M : Machine 4 := unpackMachine4 23652477217
noncomputable def c4696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0cc40f10cf7cf000c3c30fcc3ff0
noncomputable def c4696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff000c303030cc3e33083c23f08f3e
noncomputable def c4696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4696tl c4696tr
noncomputable def c4696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4696t⟩
theorem c4696tl_closed : every (GhostNGram.checkLocal c4696M c4696S 1) c4696tl.values = true := by
  decide +kernel
theorem c4696tr_closed : every (GhostNGram.checkLocal c4696M c4696S 1) c4696tr.values = true := by
  decide +kernel
theorem c4696t_closed : every (GhostNGram.checkLocal c4696M c4696S 1) c4696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4696tl c4696tr (by decide +kernel) c4696tl_closed c4696tr_closed
noncomputable def c4696 : VerifiedNonhalting4 := ⟨c4696M,
  GhostNGram.check_neverHalts c4696M c4696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4696t_closed)⟩
noncomputable def c4697M : Machine 4 := unpackMachine4 23844477217
noncomputable def c4697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf40f130f433df3c3ff000c3c30fcc0331
noncomputable def c4697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3cf80f303fcfc23ff4cc20f08c3e
noncomputable def c4697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4697tl c4697tr
noncomputable def c4697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4697t⟩
theorem c4697tl_closed : every (GhostNGram.checkLocal c4697M c4697S 1) c4697tl.values = true := by
  decide +kernel
theorem c4697tr_closed : every (GhostNGram.checkLocal c4697M c4697S 1) c4697tr.values = true := by
  decide +kernel
theorem c4697t_closed : every (GhostNGram.checkLocal c4697M c4697S 1) c4697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4697tl c4697tr (by decide +kernel) c4697tl_closed c4697tr_closed
noncomputable def c4697 : VerifiedNonhalting4 := ⟨c4697M,
  GhostNGram.check_neverHalts c4697M c4697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4697t_closed)⟩
noncomputable def c4698M : Machine 4 := unpackMachine4 23908477217
noncomputable def c4698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433103c7cf000c3c30fcc3ff0
noncomputable def c4698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3e03ccfc23ff4cc20f08c3e
noncomputable def c4698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4698tl c4698tr
noncomputable def c4698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4698t⟩
theorem c4698tl_closed : every (GhostNGram.checkLocal c4698M c4698S 1) c4698tl.values = true := by
  decide +kernel
theorem c4698tr_closed : every (GhostNGram.checkLocal c4698M c4698S 1) c4698tr.values = true := by
  decide +kernel
theorem c4698t_closed : every (GhostNGram.checkLocal c4698M c4698S 1) c4698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4698tl c4698tr (by decide +kernel) c4698tl_closed c4698tr_closed
noncomputable def c4698 : VerifiedNonhalting4 := ⟨c4698M,
  GhostNGram.check_neverHalts c4698M c4698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4698t_closed)⟩
noncomputable def c4699M : Machine 4 := unpackMachine4 24228477217
noncomputable def c4699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433103c7cf000c3c30fcc3ff0
noncomputable def c4699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3e03ccfc23ff4cc20f08c3e
noncomputable def c4699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4699tl c4699tr
noncomputable def c4699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4699t⟩
theorem c4699tl_closed : every (GhostNGram.checkLocal c4699M c4699S 1) c4699tl.values = true := by
  decide +kernel
theorem c4699tr_closed : every (GhostNGram.checkLocal c4699M c4699S 1) c4699tr.values = true := by
  decide +kernel
theorem c4699t_closed : every (GhostNGram.checkLocal c4699M c4699S 1) c4699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4699tl c4699tr (by decide +kernel) c4699tl_closed c4699tr_closed
noncomputable def c4699 : VerifiedNonhalting4 := ⟨c4699M,
  GhostNGram.check_neverHalts c4699M c4699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4699t_closed)⟩
noncomputable def c4700M : Machine 4 := unpackMachine4 24292477217
noncomputable def c4700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0cc40f10cf7cf000c3c30fcc3ff0
noncomputable def c4700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0f30fccc3e33083c23f08f3e
noncomputable def c4700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4700tl c4700tr
noncomputable def c4700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4700t⟩
theorem c4700tl_closed : every (GhostNGram.checkLocal c4700M c4700S 1) c4700tl.values = true := by
  decide +kernel
theorem c4700tr_closed : every (GhostNGram.checkLocal c4700M c4700S 1) c4700tr.values = true := by
  decide +kernel
theorem c4700t_closed : every (GhostNGram.checkLocal c4700M c4700S 1) c4700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4700tl c4700tr (by decide +kernel) c4700tl_closed c4700tr_closed
noncomputable def c4700 : VerifiedNonhalting4 := ⟨c4700M,
  GhostNGram.check_neverHalts c4700M c4700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4700t_closed)⟩
noncomputable def c4701M : Machine 4 := unpackMachine4 23076637217
noncomputable def c4701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83ff0f080020c08c3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4701t⟩
theorem c4701t_closed : every (GhostNGram.checkLocal c4701M c4701S 1) c4701t.values = true := by
  decide +kernel
noncomputable def c4701 : VerifiedNonhalting4 := ⟨c4701M,
  GhostNGram.check_neverHalts c4701M c4701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4701t_closed)⟩
noncomputable def c4702M : Machine 4 := unpackMachine4 23268797217
noncomputable def c4702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f08c3e0c0ccfd00c3c3003c40c2
noncomputable def c4702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4702t⟩
theorem c4702t_closed : every (GhostNGram.checkLocal c4702M c4702S 1) c4702t.values = true := by
  decide +kernel
noncomputable def c4702 : VerifiedNonhalting4 := ⟨c4702M,
  GhostNGram.check_neverHalts c4702M c4702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4702t_closed)⟩
noncomputable def c4703M : Machine 4 := unpackMachine4 23332797217
noncomputable def c4703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3c30c0c0c300fc0c20f080f100c3c3033f4c3e
noncomputable def c4703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4703t⟩
theorem c4703t_closed : every (GhostNGram.checkLocal c4703M c4703S 1) c4703t.values = true := by
  decide +kernel
noncomputable def c4703 : VerifiedNonhalting4 := ⟨c4703M,
  GhostNGram.check_neverHalts c4703M c4703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4703t_closed)⟩
noncomputable def c4704M : Machine 4 := unpackMachine4 23460797217
noncomputable def c4704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030ffcc3e3ff43c23cfbff003c7f3000c3c30f3c0cfd
noncomputable def c4704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4704t⟩
theorem c4704t_closed : every (GhostNGram.checkLocal c4704M c4704S 1) c4704t.values = true := by
  decide +kernel
noncomputable def c4704 : VerifiedNonhalting4 := ⟨c4704M,
  GhostNGram.check_neverHalts c4704M c4704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4704t_closed)⟩
noncomputable def c4705M : Machine 4 := unpackMachine4 23524797217
noncomputable def c4705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd00c40f133f7cf000c3c30fcc3ff0
noncomputable def c4705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc30300fcc3e3c080c20f08f3e
noncomputable def c4705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c4705tl c4705tr
noncomputable def c4705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4705t⟩
theorem c4705tl_closed : every (GhostNGram.checkLocal c4705M c4705S 1) c4705tl.values = true := by
  decide +kernel
theorem c4705tr_closed : every (GhostNGram.checkLocal c4705M c4705S 1) c4705tr.values = true := by
  decide +kernel
theorem c4705t_closed : every (GhostNGram.checkLocal c4705M c4705S 1) c4705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c4705tl c4705tr (by decide +kernel) c4705tl_closed c4705tr_closed
noncomputable def c4705 : VerifiedNonhalting4 := ⟨c4705M,
  GhostNGram.check_neverHalts c4705M c4705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4705t_closed)⟩
noncomputable def c4706M : Machine 4 := unpackMachine4 23588797217
noncomputable def c4706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff000c30330f80020f08f3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4706t⟩
theorem c4706t_closed : every (GhostNGram.checkLocal c4706M c4706S 1) c4706t.values = true := by
  decide +kernel
noncomputable def c4706 : VerifiedNonhalting4 := ⟨c4706M,
  GhostNGram.check_neverHalts c4706M c4706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4706t_closed)⟩
noncomputable def c4707M : Machine 4 := unpackMachine4 23652797217
noncomputable def c4707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3ff3cf83c230f800333f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4707t⟩
theorem c4707t_closed : every (GhostNGram.checkLocal c4707M c4707S 1) c4707t.values = true := by
  decide +kernel
noncomputable def c4707 : VerifiedNonhalting4 := ⟨c4707M,
  GhostNGram.check_neverHalts c4707M c4707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4707t_closed)⟩
noncomputable def c4708M : Machine 4 := unpackMachine4 23908797217
noncomputable def c4708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40f133f7cf000c3c30fcc3ff0
noncomputable def c4708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3330cfcc3e33083c23f08f3e
noncomputable def c4708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c4708tl c4708tr
noncomputable def c4708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4708t⟩
theorem c4708tl_closed : every (GhostNGram.checkLocal c4708M c4708S 1) c4708tl.values = true := by
  decide +kernel
theorem c4708tr_closed : every (GhostNGram.checkLocal c4708M c4708S 1) c4708tr.values = true := by
  decide +kernel
theorem c4708t_closed : every (GhostNGram.checkLocal c4708M c4708S 1) c4708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c4708tl c4708tr (by decide +kernel) c4708tl_closed c4708tr_closed
noncomputable def c4708 : VerifiedNonhalting4 := ⟨c4708M,
  GhostNGram.check_neverHalts c4708M c4708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4708t_closed)⟩
noncomputable def c4709M : Machine 4 := unpackMachine4 24164797217
noncomputable def c4709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330ffcc3e3ff43c23cfbff003c7f3000c3c30f3c0cfd
noncomputable def c4709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4709t⟩
theorem c4709t_closed : every (GhostNGram.checkLocal c4709M c4709S 1) c4709t.values = true := by
  decide +kernel
noncomputable def c4709 : VerifiedNonhalting4 := ⟨c4709M,
  GhostNGram.check_neverHalts c4709M c4709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4709t_closed)⟩
noncomputable def c4710M : Machine 4 := unpackMachine4 24228797217
noncomputable def c4710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc3ff30f80c20f08f3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4710t⟩
theorem c4710t_closed : every (GhostNGram.checkLocal c4710M c4710S 1) c4710t.values = true := by
  decide +kernel
noncomputable def c4710 : VerifiedNonhalting4 := ⟨c4710M,
  GhostNGram.check_neverHalts c4710M c4710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4710t_closed)⟩
noncomputable def c4711M : Machine 4 := unpackMachine4 24292797217
noncomputable def c4711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff03cc3f33cf83c230f833333f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4711t⟩
theorem c4711t_closed : every (GhostNGram.checkLocal c4711M c4711S 1) c4711t.values = true := by
  decide +kernel
noncomputable def c4711 : VerifiedNonhalting4 := ⟨c4711M,
  GhostNGram.check_neverHalts c4711M c4711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4711t_closed)⟩
noncomputable def c4712M : Machine 4 := unpackMachine4 23077117237
noncomputable def c4712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13f303cccf33fcc33300ccc33000c00c3c30c033ccc
noncomputable def c4712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffcffefffb3ff0ffbff230fb3f2f3f43f23fcb3fe
noncomputable def c4712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4712tl c4712tr
noncomputable def c4712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4712t⟩
theorem c4712tl_closed : every (GhostNGram.checkLocal c4712M c4712S 1) c4712tl.values = true := by
  decide +kernel
theorem c4712tr_closed : every (GhostNGram.checkLocal c4712M c4712S 1) c4712tr.values = true := by
  decide +kernel
theorem c4712t_closed : every (GhostNGram.checkLocal c4712M c4712S 1) c4712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4712tl c4712tr (by decide +kernel) c4712tl_closed c4712tr_closed
noncomputable def c4712 : VerifiedNonhalting4 := ⟨c4712M,
  GhostNGram.check_neverHalts c4712M c4712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4712t_closed)⟩
noncomputable def c4713M : Machine 4 := unpackMachine4 23077117337
noncomputable def c4713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30f8f3e3ff40f133f43f23333ff00c33f3000c3c30f3c0fcc
noncomputable def c4713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4713t⟩
theorem c4713t_closed : every (GhostNGram.checkLocal c4713M c4713S 1) c4713t.values = true := by
  decide +kernel
noncomputable def c4713 : VerifiedNonhalting4 := ⟨c4713M,
  GhostNGram.check_neverHalts c4713M c4713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4713t_closed)⟩
noncomputable def c4714M : Machine 4 := unpackMachine4 23077117397
noncomputable def c4714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3333cf000c3c30fcc3ff0
noncomputable def c4714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3cf803f0cfc3f233f4ffd03c8c3e
noncomputable def c4714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4714tl c4714tr
noncomputable def c4714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4714t⟩
theorem c4714tl_closed : every (GhostNGram.checkLocal c4714M c4714S 1) c4714tl.values = true := by
  decide +kernel
theorem c4714tr_closed : every (GhostNGram.checkLocal c4714M c4714S 1) c4714tr.values = true := by
  decide +kernel
theorem c4714t_closed : every (GhostNGram.checkLocal c4714M c4714S 1) c4714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4714tl c4714tr (by decide +kernel) c4714tl_closed c4714tr_closed
noncomputable def c4714 : VerifiedNonhalting4 := ⟨c4714M,
  GhostNGram.check_neverHalts c4714M c4714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4714t_closed)⟩
noncomputable def c4715M : Machine 4 := unpackMachine4 23077117437
noncomputable def c4715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c4715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcffe0fc8c3e0ffbffe
noncomputable def c4715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4715tl c4715tr
noncomputable def c4715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4715t⟩
theorem c4715tl_closed : every (GhostNGram.checkLocal c4715M c4715S 1) c4715tl.values = true := by
  decide +kernel
theorem c4715tr_closed : every (GhostNGram.checkLocal c4715M c4715S 1) c4715tr.values = true := by
  decide +kernel
theorem c4715t_closed : every (GhostNGram.checkLocal c4715M c4715S 1) c4715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4715tl c4715tr (by decide +kernel) c4715tl_closed c4715tr_closed
noncomputable def c4715 : VerifiedNonhalting4 := ⟨c4715M,
  GhostNGram.check_neverHalts c4715M c4715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4715t_closed)⟩
noncomputable def c4716M : Machine 4 := unpackMachine4 23077117457
noncomputable def c4716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fbffd0fc83fe33f40f1f0f4cfc00c3c303ff3cfd
noncomputable def c4716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4716t⟩
theorem c4716t_closed : every (GhostNGram.checkLocal c4716M c4716S 1) c4716t.values = true := by
  decide +kernel
noncomputable def c4716 : VerifiedNonhalting4 := ⟨c4716M,
  GhostNGram.check_neverHalts c4716M c4716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4716t_closed)⟩
noncomputable def c4717M : Machine 4 := unpackMachine4 23077117477
noncomputable def c4717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7ffc03c4cfd33f3cfc00c3c30f0f0ffc
noncomputable def c4717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fe0fc8c3ef0f8ffe
noncomputable def c4717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4717tl c4717tr
noncomputable def c4717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4717t⟩
theorem c4717tl_closed : every (GhostNGram.checkLocal c4717M c4717S 1) c4717tl.values = true := by
  decide +kernel
theorem c4717tr_closed : every (GhostNGram.checkLocal c4717M c4717S 1) c4717tr.values = true := by
  decide +kernel
theorem c4717t_closed : every (GhostNGram.checkLocal c4717M c4717S 1) c4717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4717tl c4717tr (by decide +kernel) c4717tl_closed c4717tr_closed
noncomputable def c4717 : VerifiedNonhalting4 := ⟨c4717M,
  GhostNGram.check_neverHalts c4717M c4717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4717t_closed)⟩
noncomputable def c4718M : Machine 4 := unpackMachine4 23077117537
noncomputable def c4718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c00c3c300fc0cfc
noncomputable def c4718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff83f203c43f133f4c3e
noncomputable def c4718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4718tl c4718tr
noncomputable def c4718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4718t⟩
theorem c4718tl_closed : every (GhostNGram.checkLocal c4718M c4718S 1) c4718tl.values = true := by
  decide +kernel
theorem c4718tr_closed : every (GhostNGram.checkLocal c4718M c4718S 1) c4718tr.values = true := by
  decide +kernel
theorem c4718t_closed : every (GhostNGram.checkLocal c4718M c4718S 1) c4718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4718tl c4718tr (by decide +kernel) c4718tl_closed c4718tr_closed
noncomputable def c4718 : VerifiedNonhalting4 := ⟨c4718M,
  GhostNGram.check_neverHalts c4718M c4718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4718t_closed)⟩
noncomputable def c4719M : Machine 4 := unpackMachine4 23077117577
noncomputable def c4719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f230f83fe3ff00f100c3c3033f0cfd
noncomputable def c4719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4719t⟩
theorem c4719t_closed : every (GhostNGram.checkLocal c4719M c4719S 1) c4719t.values = true := by
  decide +kernel
noncomputable def c4719 : VerifiedNonhalting4 := ⟨c4719M,
  GhostNGram.check_neverHalts c4719M c4719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4719t_closed)⟩
noncomputable def c4720M : Machine 4 := unpackMachine4 23077117597
noncomputable def c4720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f43f230f8ffc00c3c3033f00f1
noncomputable def c4720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4720t⟩
theorem c4720t_closed : every (GhostNGram.checkLocal c4720M c4720S 1) c4720t.values = true := by
  decide +kernel
noncomputable def c4720 : VerifiedNonhalting4 := ⟨c4720M,
  GhostNGram.check_neverHalts c4720M c4720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4720t_closed)⟩
noncomputable def c4721M : Machine 4 := unpackMachine4 23077277217
noncomputable def c4721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f230f8cfd00c3c3003c4ffd
noncomputable def c4721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4721t⟩
theorem c4721t_closed : every (GhostNGram.checkLocal c4721M c4721S 1) c4721t.values = true := by
  decide +kernel
noncomputable def c4721 : VerifiedNonhalting4 := ⟨c4721M,
  GhostNGram.check_neverHalts c4721M c4721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4721t_closed)⟩
noncomputable def c4722M : Machine 4 := unpackMachine4 23077437237
noncomputable def c4722tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccf0300ccc33000c00c3030f0c300c
noncomputable def c4722tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7fcc0f333cc3f300f1
noncomputable def c4722tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c4722tll c4722tlr
noncomputable def c4722trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c3ef0f8ff2f3f43f2cfcbff2
noncomputable def c4722trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffffe0ffb3fe3ff83ff
noncomputable def c4722tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4722trl c4722trr
noncomputable def c4722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4722tl c4722tr
noncomputable def c4722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4722t⟩
theorem c4722tll_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722tll.values = true := by
  decide +kernel
theorem c4722tlr_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722tlr.values = true := by
  decide +kernel
theorem c4722tl_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c4722tll c4722tlr (by decide +kernel) c4722tll_closed c4722tlr_closed
theorem c4722trl_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722trl.values = true := by
  decide +kernel
theorem c4722trr_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722trr.values = true := by
  decide +kernel
theorem c4722tr_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4722trl c4722trr (by decide +kernel) c4722trl_closed c4722trr_closed
theorem c4722t_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4722tl c4722tr (by decide +kernel) c4722tl_closed c4722tr_closed
noncomputable def c4722 : VerifiedNonhalting4 := ⟨c4722M,
  GhostNGram.check_neverHalts c4722M c4722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4722t_closed)⟩
noncomputable def c4723M : Machine 4 := unpackMachine4 23077437337
noncomputable def c4723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c4723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcf3e33f8ffe3ff43f2ff300f133f4c3e
noncomputable def c4723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c4723tl c4723tr
noncomputable def c4723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4723t⟩
theorem c4723tl_closed : every (GhostNGram.checkLocal c4723M c4723S 1) c4723tl.values = true := by
  decide +kernel
theorem c4723tr_closed : every (GhostNGram.checkLocal c4723M c4723S 1) c4723tr.values = true := by
  decide +kernel
theorem c4723t_closed : every (GhostNGram.checkLocal c4723M c4723S 1) c4723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c4723tl c4723tr (by decide +kernel) c4723tl_closed c4723tr_closed
noncomputable def c4723 : VerifiedNonhalting4 := ⟨c4723M,
  GhostNGram.check_neverHalts c4723M c4723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4723t_closed)⟩
noncomputable def c4724M : Machine 4 := unpackMachine4 23077437357
noncomputable def c4724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c4724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfe3ff80ff0fc8c3e3cf4cfd3ff4f3e
noncomputable def c4724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c4724tl c4724tr
noncomputable def c4724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4724t⟩
theorem c4724tl_closed : every (GhostNGram.checkLocal c4724M c4724S 1) c4724tl.values = true := by
  decide +kernel
theorem c4724tr_closed : every (GhostNGram.checkLocal c4724M c4724S 1) c4724tr.values = true := by
  decide +kernel
theorem c4724t_closed : every (GhostNGram.checkLocal c4724M c4724S 1) c4724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c4724tl c4724tr (by decide +kernel) c4724tl_closed c4724tr_closed
noncomputable def c4724 : VerifiedNonhalting4 := ⟨c4724M,
  GhostNGram.check_neverHalts c4724M c4724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4724t_closed)⟩
noncomputable def c4725M : Machine 4 := unpackMachine4 23077437377
noncomputable def c4725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccfe3ff8c3e3ff43f23cf80f1f333fccffc0030f0c3cf0f030cfd
noncomputable def c4725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4725t⟩
theorem c4725t_closed : every (GhostNGram.checkLocal c4725M c4725S 1) c4725t.values = true := by
  decide +kernel
noncomputable def c4725 : VerifiedNonhalting4 := ⟨c4725M,
  GhostNGram.check_neverHalts c4725M c4725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4725t_closed)⟩
noncomputable def c4726M : Machine 4 := unpackMachine4 23077437397
noncomputable def c4726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f13c33f0cf333ff03033f3000c3c30f3c3c0c
noncomputable def c4726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc3ff3ff803f30fcf3e03f83f23ff40f230f8cfe
noncomputable def c4726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4726tl c4726tr
noncomputable def c4726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4726t⟩
theorem c4726tl_closed : every (GhostNGram.checkLocal c4726M c4726S 1) c4726tl.values = true := by
  decide +kernel
theorem c4726tr_closed : every (GhostNGram.checkLocal c4726M c4726S 1) c4726tr.values = true := by
  decide +kernel
theorem c4726t_closed : every (GhostNGram.checkLocal c4726M c4726S 1) c4726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4726tl c4726tr (by decide +kernel) c4726tl_closed c4726tr_closed
noncomputable def c4726 : VerifiedNonhalting4 := ⟨c4726M,
  GhostNGram.check_neverHalts c4726M c4726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4726t_closed)⟩
noncomputable def c4727M : Machine 4 := unpackMachine4 23077437437
noncomputable def c4727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c4727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fe0fc8c3e33f8ffe
noncomputable def c4727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4727tl c4727tr
noncomputable def c4727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4727t⟩
theorem c4727tl_closed : every (GhostNGram.checkLocal c4727M c4727S 1) c4727tl.values = true := by
  decide +kernel
theorem c4727tr_closed : every (GhostNGram.checkLocal c4727M c4727S 1) c4727tr.values = true := by
  decide +kernel
theorem c4727t_closed : every (GhostNGram.checkLocal c4727M c4727S 1) c4727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4727tl c4727tr (by decide +kernel) c4727tl_closed c4727tr_closed
noncomputable def c4727 : VerifiedNonhalting4 := ⟨c4727M,
  GhostNGram.check_neverHalts c4727M c4727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4727t_closed)⟩
noncomputable def c4728M : Machine 4 := unpackMachine4 23077437457
noncomputable def c4728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0c40f1f0f7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c4728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3fe3ff8c3ef0c83f233fbffe
noncomputable def c4728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4728tl c4728tr
noncomputable def c4728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4728t⟩
theorem c4728tl_closed : every (GhostNGram.checkLocal c4728M c4728S 1) c4728tl.values = true := by
  decide +kernel
theorem c4728tr_closed : every (GhostNGram.checkLocal c4728M c4728S 1) c4728tr.values = true := by
  decide +kernel
theorem c4728t_closed : every (GhostNGram.checkLocal c4728M c4728S 1) c4728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4728tl c4728tr (by decide +kernel) c4728tl_closed c4728tr_closed
noncomputable def c4728 : VerifiedNonhalting4 := ⟨c4728M,
  GhostNGram.check_neverHalts c4728M c4728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4728t_closed)⟩
noncomputable def c4729M : Machine 4 := unpackMachine4 23077437477
noncomputable def c4729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdf0cbffc03c4cfd33f3cfc00c3c30f0f0ffc
noncomputable def c4729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fe30fbc3e33f8ffe
noncomputable def c4729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4729tl c4729tr
noncomputable def c4729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4729t⟩
theorem c4729tl_closed : every (GhostNGram.checkLocal c4729M c4729S 1) c4729tl.values = true := by
  decide +kernel
theorem c4729tr_closed : every (GhostNGram.checkLocal c4729M c4729S 1) c4729tr.values = true := by
  decide +kernel
theorem c4729t_closed : every (GhostNGram.checkLocal c4729M c4729S 1) c4729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4729tl c4729tr (by decide +kernel) c4729tl_closed c4729tr_closed
noncomputable def c4729 : VerifiedNonhalting4 := ⟨c4729M,
  GhostNGram.check_neverHalts c4729M c4729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4729t_closed)⟩
noncomputable def c4730M : Machine 4 := unpackMachine4 23077437537
noncomputable def c4730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c00c3c300fc0cfc
noncomputable def c4730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff83f203c43f133f4c3e
noncomputable def c4730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4730tl c4730tr
noncomputable def c4730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4730t⟩
theorem c4730tl_closed : every (GhostNGram.checkLocal c4730M c4730S 1) c4730tl.values = true := by
  decide +kernel
theorem c4730tr_closed : every (GhostNGram.checkLocal c4730M c4730S 1) c4730tr.values = true := by
  decide +kernel
theorem c4730t_closed : every (GhostNGram.checkLocal c4730M c4730S 1) c4730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4730tl c4730tr (by decide +kernel) c4730tl_closed c4730tr_closed
noncomputable def c4730 : VerifiedNonhalting4 := ⟨c4730M,
  GhostNGram.check_neverHalts c4730M c4730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4730t_closed)⟩
noncomputable def c4731M : Machine 4 := unpackMachine4 23077437557
noncomputable def c4731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0ffcc3e3ff43f233fbffc03c7c3c00c3c30f3f0cfd
noncomputable def c4731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4731t⟩
theorem c4731t_closed : every (GhostNGram.checkLocal c4731M c4731S 1) c4731t.values = true := by
  decide +kernel
noncomputable def c4731 : VerifiedNonhalting4 := ⟨c4731M,
  GhostNGram.check_neverHalts c4731M c4731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4731t_closed)⟩
noncomputable def c4732M : Machine 4 := unpackMachine4 23077437577
noncomputable def c4732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83ff0fc8c3e33fbffc03c7c3c00c3c30f3f0cfd
noncomputable def c4732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4732t⟩
theorem c4732t_closed : every (GhostNGram.checkLocal c4732M c4732S 1) c4732t.values = true := by
  decide +kernel
noncomputable def c4732 : VerifiedNonhalting4 := ⟨c4732M,
  GhostNGram.check_neverHalts c4732M c4732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4732t_closed)⟩
noncomputable def c4733M : Machine 4 := unpackMachine4 23077437597
noncomputable def c4733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff0cfc00c3c30f0f3cfc
noncomputable def c4733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3fe0fc8c3e33f8ffe
noncomputable def c4733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4733tl c4733tr
noncomputable def c4733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4733t⟩
theorem c4733tl_closed : every (GhostNGram.checkLocal c4733M c4733S 1) c4733tl.values = true := by
  decide +kernel
theorem c4733tr_closed : every (GhostNGram.checkLocal c4733M c4733S 1) c4733tr.values = true := by
  decide +kernel
theorem c4733t_closed : every (GhostNGram.checkLocal c4733M c4733S 1) c4733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4733tl c4733tr (by decide +kernel) c4733tl_closed c4733tr_closed
noncomputable def c4733 : VerifiedNonhalting4 := ⟨c4733M,
  GhostNGram.check_neverHalts c4733M c4733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4733t_closed)⟩
noncomputable def c4734M : Machine 4 := unpackMachine4 23077597237
noncomputable def c4734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03c70f13f303cccf33fcc33300ccc33000c00c3c30c033ccc
noncomputable def c4734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ffffe33fc3ffcff8c3e0ff8ff20fcb3f2ffc8ffe
noncomputable def c4734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4734tl c4734tr
noncomputable def c4734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4734t⟩
theorem c4734tl_closed : every (GhostNGram.checkLocal c4734M c4734S 1) c4734tl.values = true := by
  decide +kernel
theorem c4734tr_closed : every (GhostNGram.checkLocal c4734M c4734S 1) c4734tr.values = true := by
  decide +kernel
theorem c4734t_closed : every (GhostNGram.checkLocal c4734M c4734S 1) c4734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4734tl c4734tr (by decide +kernel) c4734tl_closed c4734tr_closed
noncomputable def c4734 : VerifiedNonhalting4 := ⟨c4734M,
  GhostNGram.check_neverHalts c4734M c4734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4734t_closed)⟩
noncomputable def c4735M : Machine 4 := unpackMachine4 23077597337
noncomputable def c4735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10c30ccc3f33cf000c3c30fcc3ff0
noncomputable def c4735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcf3e3ff43f230f83fe
noncomputable def c4735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4735tl c4735tr
noncomputable def c4735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4735t⟩
theorem c4735tl_closed : every (GhostNGram.checkLocal c4735M c4735S 1) c4735tl.values = true := by
  decide +kernel
theorem c4735tr_closed : every (GhostNGram.checkLocal c4735M c4735S 1) c4735tr.values = true := by
  decide +kernel
theorem c4735t_closed : every (GhostNGram.checkLocal c4735M c4735S 1) c4735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4735tl c4735tr (by decide +kernel) c4735tl_closed c4735tr_closed
noncomputable def c4735 : VerifiedNonhalting4 := ⟨c4735M,
  GhostNGram.check_neverHalts c4735M c4735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4735t_closed)⟩
noncomputable def c4736M : Machine 4 := unpackMachine4 23077597397
noncomputable def c4736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f4ffd3330fcc03c7ff03033f3000c3c30f3c0f0c
noncomputable def c4736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0cfcf3f33fc3fe00fcf3e0fc8c3e03f8c3f
noncomputable def c4736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4736tl c4736tr
noncomputable def c4736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4736t⟩
theorem c4736tl_closed : every (GhostNGram.checkLocal c4736M c4736S 1) c4736tl.values = true := by
  decide +kernel
theorem c4736tr_closed : every (GhostNGram.checkLocal c4736M c4736S 1) c4736tr.values = true := by
  decide +kernel
theorem c4736t_closed : every (GhostNGram.checkLocal c4736M c4736S 1) c4736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4736tl c4736tr (by decide +kernel) c4736tl_closed c4736tr_closed
noncomputable def c4736 : VerifiedNonhalting4 := ⟨c4736M,
  GhostNGram.check_neverHalts c4736M c4736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4736t_closed)⟩
noncomputable def c4737M : Machine 4 := unpackMachine4 23077597437
noncomputable def c4737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c4737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3ffcffe0fc8c3e0ffbffe
noncomputable def c4737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4737tl c4737tr
noncomputable def c4737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4737t⟩
theorem c4737tl_closed : every (GhostNGram.checkLocal c4737M c4737S 1) c4737tl.values = true := by
  decide +kernel
theorem c4737tr_closed : every (GhostNGram.checkLocal c4737M c4737S 1) c4737tr.values = true := by
  decide +kernel
theorem c4737t_closed : every (GhostNGram.checkLocal c4737M c4737S 1) c4737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4737tl c4737tr (by decide +kernel) c4737tl_closed c4737tr_closed
noncomputable def c4737 : VerifiedNonhalting4 := ⟨c4737M,
  GhostNGram.check_neverHalts c4737M c4737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4737t_closed)⟩
noncomputable def c4738M : Machine 4 := unpackMachine4 23077597457
noncomputable def c4738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fbffd0fc83fe33f40f1f0f4cfc00c3c303ff3cfd
noncomputable def c4738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4738t⟩
theorem c4738t_closed : every (GhostNGram.checkLocal c4738M c4738S 1) c4738t.values = true := by
  decide +kernel
noncomputable def c4738 : VerifiedNonhalting4 := ⟨c4738M,
  GhostNGram.check_neverHalts c4738M c4738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4738t_closed)⟩
noncomputable def c4739M : Machine 4 := unpackMachine4 23077597537
noncomputable def c4739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c4739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ff8cff0ffccfe33f43f230f83fe
noncomputable def c4739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4739tl c4739tr
noncomputable def c4739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4739t⟩
theorem c4739tl_closed : every (GhostNGram.checkLocal c4739M c4739S 1) c4739tl.values = true := by
  decide +kernel
theorem c4739tr_closed : every (GhostNGram.checkLocal c4739M c4739S 1) c4739tr.values = true := by
  decide +kernel
theorem c4739t_closed : every (GhostNGram.checkLocal c4739M c4739S 1) c4739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4739tl c4739tr (by decide +kernel) c4739tl_closed c4739tr_closed
noncomputable def c4739 : VerifiedNonhalting4 := ⟨c4739M,
  GhostNGram.check_neverHalts c4739M c4739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4739t_closed)⟩
noncomputable def c4740M : Machine 4 := unpackMachine4 23077597577
noncomputable def c4740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30f83fe33fc0f133f4cfc00c3c303ff03f2
noncomputable def c4740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4740t⟩
theorem c4740t_closed : every (GhostNGram.checkLocal c4740M c4740S 1) c4740t.values = true := by
  decide +kernel
noncomputable def c4740 : VerifiedNonhalting4 := ⟨c4740M,
  GhostNGram.check_neverHalts c4740M c4740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4740t_closed)⟩
noncomputable def c4741M : Machine 4 := unpackMachine4 23077597597
noncomputable def c4741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30f83fe33fc0f133f4cfc00c3c303ff03f2
noncomputable def c4741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4741t⟩
theorem c4741t_closed : every (GhostNGram.checkLocal c4741M c4741S 1) c4741t.values = true := by
  decide +kernel
noncomputable def c4741 : VerifiedNonhalting4 := ⟨c4741M,
  GhostNGram.check_neverHalts c4741M c4741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4741t_closed)⟩
noncomputable def c4742M : Machine 4 := unpackMachine4 23077917237
noncomputable def c4742tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7aed99c5ba000000032815db4000e990abb0079d4c7aec01e7530abb66716e801563ccec700006667180b6a800010300558000180000000006035440000180a3d600006016f58f33b44
noncomputable def c4742tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e665edaa00799bf7adf99c56d8002e66758e2adf99c56d976d0f338d2000a00016396f5ce2d7d900003ccce0b5478003cadb6a8000de840028003cad015738b5f67547800058e
noncomputable def c4742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80622209) c4742tl c4742tr
noncomputable def c4742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3c8f33cce3999c0018000), (unpackWindows 11 3 5 0xbb69ebb1576b6a9aa3deb7956f5bd602ac0028000), c4742t⟩
theorem c4742tl_closed : every (GhostNGram.checkLocal c4742M c4742S 2) c4742tl.values = true := by
  decide +kernel
theorem c4742tr_closed : every (GhostNGram.checkLocal c4742M c4742S 2) c4742tr.values = true := by
  decide +kernel
theorem c4742t_closed : every (GhostNGram.checkLocal c4742M c4742S 2) c4742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80622209) c4742tl c4742tr (by decide +kernel) c4742tl_closed c4742tr_closed
noncomputable def c4742 : VerifiedNonhalting4 := ⟨c4742M,
  GhostNGram.check_neverHalts c4742M c4742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4742t_closed)⟩
noncomputable def c4743M : Machine 4 := unpackMachine4 23077917297
noncomputable def c4743tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f23c3c833f203fc4ffcc003c430fd03f3033cc3cf300ff0000c0f0303c3303fcc
noncomputable def c4743tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fffcffff0ffc03ff30ffc0fff303fc3ffef00fc303e0ffc8fff20cffbc0ff
noncomputable def c4743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c4743tl c4743tr
noncomputable def c4743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4743t⟩
theorem c4743tl_closed : every (GhostNGram.checkLocal c4743M c4743S 2) c4743tl.values = true := by
  decide +kernel
theorem c4743tr_closed : every (GhostNGram.checkLocal c4743M c4743S 2) c4743tr.values = true := by
  decide +kernel
theorem c4743t_closed : every (GhostNGram.checkLocal c4743M c4743S 2) c4743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c4743tl c4743tr (by decide +kernel) c4743tl_closed c4743tr_closed
noncomputable def c4743 : VerifiedNonhalting4 := ⟨c4743M,
  GhostNGram.check_neverHalts c4743M c4743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4743t_closed)⟩
noncomputable def c4744M : Machine 4 := unpackMachine4 23077917337
noncomputable def c4744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc3000c3033c0cf3c03f000c3c30fcc3ff0
noncomputable def c4744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0ffcc3e3cf8cfe33f4ffdff300f10fc43f2
noncomputable def c4744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c4744tl c4744tr
noncomputable def c4744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4744t⟩
theorem c4744tl_closed : every (GhostNGram.checkLocal c4744M c4744S 1) c4744tl.values = true := by
  decide +kernel
theorem c4744tr_closed : every (GhostNGram.checkLocal c4744M c4744S 1) c4744tr.values = true := by
  decide +kernel
theorem c4744t_closed : every (GhostNGram.checkLocal c4744M c4744S 1) c4744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c4744tl c4744tr (by decide +kernel) c4744tl_closed c4744tr_closed
noncomputable def c4744 : VerifiedNonhalting4 := ⟨c4744M,
  GhostNGram.check_neverHalts c4744M c4744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4744t_closed)⟩
noncomputable def c4745M : Machine 4 := unpackMachine4 23077917357
noncomputable def c4745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc03c7c0cfc33cccf3c03f000c3c30fcc3ff0
noncomputable def c4745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcf3e33f8ffe3ff43f230f4f3d33f4c3e
noncomputable def c4745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4745tl c4745tr
noncomputable def c4745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4745t⟩
theorem c4745tl_closed : every (GhostNGram.checkLocal c4745M c4745S 1) c4745tl.values = true := by
  decide +kernel
theorem c4745tr_closed : every (GhostNGram.checkLocal c4745M c4745S 1) c4745tr.values = true := by
  decide +kernel
theorem c4745t_closed : every (GhostNGram.checkLocal c4745M c4745S 1) c4745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4745tl c4745tr (by decide +kernel) c4745tl_closed c4745tr_closed
noncomputable def c4745 : VerifiedNonhalting4 := ⟨c4745M,
  GhostNGram.check_neverHalts c4745M c4745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4745t_closed)⟩
noncomputable def c4746M : Machine 4 := unpackMachine4 23077917377
noncomputable def c4746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f033cccff303f000c3c30f3c3ff0
noncomputable def c4746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff8c3e33f4ffd0fc8f3e
noncomputable def c4746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4746tl c4746tr
noncomputable def c4746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4746t⟩
theorem c4746tl_closed : every (GhostNGram.checkLocal c4746M c4746S 1) c4746tl.values = true := by
  decide +kernel
theorem c4746tr_closed : every (GhostNGram.checkLocal c4746M c4746S 1) c4746tr.values = true := by
  decide +kernel
theorem c4746t_closed : every (GhostNGram.checkLocal c4746M c4746S 1) c4746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4746tl c4746tr (by decide +kernel) c4746tl_closed c4746tr_closed
noncomputable def c4746 : VerifiedNonhalting4 := ⟨c4746M,
  GhostNGram.check_neverHalts c4746M c4746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4746t_closed)⟩
noncomputable def c4747M : Machine 4 := unpackMachine4 23077917397
noncomputable def c4747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc03c7f0cf030f0cf3303f0ffc3f3000c3c30f3c0c0c
noncomputable def c4747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f0ffc03f33f8ffe30fcc3e3cf80f233f4ffd0fc80fe
noncomputable def c4747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4747tl c4747tr
noncomputable def c4747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4747t⟩
theorem c4747tl_closed : every (GhostNGram.checkLocal c4747M c4747S 1) c4747tl.values = true := by
  decide +kernel
theorem c4747tr_closed : every (GhostNGram.checkLocal c4747M c4747S 1) c4747tr.values = true := by
  decide +kernel
theorem c4747t_closed : every (GhostNGram.checkLocal c4747M c4747S 1) c4747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4747tl c4747tr (by decide +kernel) c4747tl_closed c4747tr_closed
noncomputable def c4747 : VerifiedNonhalting4 := ⟨c4747M,
  GhostNGram.check_neverHalts c4747M c4747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4747t_closed)⟩
noncomputable def c4748M : Machine 4 := unpackMachine4 23077917437
noncomputable def c4748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f1f0f0cfc00c3c300fc3cfc
noncomputable def c4748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff33f83fef3f43f230f8ffe
noncomputable def c4748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4748tl c4748tr
noncomputable def c4748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4748t⟩
theorem c4748tl_closed : every (GhostNGram.checkLocal c4748M c4748S 1) c4748tl.values = true := by
  decide +kernel
theorem c4748tr_closed : every (GhostNGram.checkLocal c4748M c4748S 1) c4748tr.values = true := by
  decide +kernel
theorem c4748t_closed : every (GhostNGram.checkLocal c4748M c4748S 1) c4748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4748tl c4748tr (by decide +kernel) c4748tl_closed c4748tr_closed
noncomputable def c4748 : VerifiedNonhalting4 := ⟨c4748M,
  GhostNGram.check_neverHalts c4748M c4748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4748t_closed)⟩
noncomputable def c4749M : Machine 4 := unpackMachine4 23077917457
noncomputable def c4749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f40f1fff3c310fc4cfcf3f03f000c3c30f0f0ffc
noncomputable def c4749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffff8cff0ffccfe0ff83f2fff7c3230f8ffe
noncomputable def c4749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4749tl c4749tr
noncomputable def c4749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4749t⟩
theorem c4749tl_closed : every (GhostNGram.checkLocal c4749M c4749S 1) c4749tl.values = true := by
  decide +kernel
theorem c4749tr_closed : every (GhostNGram.checkLocal c4749M c4749S 1) c4749tr.values = true := by
  decide +kernel
theorem c4749t_closed : every (GhostNGram.checkLocal c4749M c4749S 1) c4749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4749tl c4749tr (by decide +kernel) c4749tl_closed c4749tr_closed
noncomputable def c4749 : VerifiedNonhalting4 := ⟨c4749M,
  GhostNGram.check_neverHalts c4749M c4749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4749t_closed)⟩
noncomputable def c4750M : Machine 4 := unpackMachine4 23077917477
noncomputable def c4750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00f10fc4cfcf3f03f000c3c30f0f0ffc
noncomputable def c4750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfe0fc8c3ef0f83fe
noncomputable def c4750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4750tl c4750tr
noncomputable def c4750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4750t⟩
theorem c4750tl_closed : every (GhostNGram.checkLocal c4750M c4750S 1) c4750tl.values = true := by
  decide +kernel
theorem c4750tr_closed : every (GhostNGram.checkLocal c4750M c4750S 1) c4750tr.values = true := by
  decide +kernel
theorem c4750t_closed : every (GhostNGram.checkLocal c4750M c4750S 1) c4750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4750tl c4750tr (by decide +kernel) c4750tl_closed c4750tr_closed
noncomputable def c4750 : VerifiedNonhalting4 := ⟨c4750M,
  GhostNGram.check_neverHalts c4750M c4750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4750t_closed)⟩
noncomputable def c4751M : Machine 4 := unpackMachine4 23077917537
noncomputable def c4751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c00c3c300fc0cfc
noncomputable def c4751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff83f203c43f133f4c3e
noncomputable def c4751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4751tl c4751tr
noncomputable def c4751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4751t⟩
theorem c4751tl_closed : every (GhostNGram.checkLocal c4751M c4751S 1) c4751tl.values = true := by
  decide +kernel
theorem c4751tr_closed : every (GhostNGram.checkLocal c4751M c4751S 1) c4751tr.values = true := by
  decide +kernel
theorem c4751t_closed : every (GhostNGram.checkLocal c4751M c4751S 1) c4751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4751tl c4751tr (by decide +kernel) c4751tl_closed c4751tr_closed
noncomputable def c4751 : VerifiedNonhalting4 := ⟨c4751M,
  GhostNGram.check_neverHalts c4751M c4751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4751t_closed)⟩
noncomputable def c4752M : Machine 4 := unpackMachine4 23077917557
noncomputable def c4752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33f8ffe0fc8cfd3ff4c3e03c7cfcfff03f000c3c30f0f03f1
noncomputable def c4752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4752t⟩
theorem c4752t_closed : every (GhostNGram.checkLocal c4752M c4752S 1) c4752t.values = true := by
  decide +kernel
noncomputable def c4752 : VerifiedNonhalting4 := ⟨c4752M,
  GhostNGram.check_neverHalts c4752M c4752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4752t_closed)⟩
noncomputable def c4753M : Machine 4 := unpackMachine4 23077917577
noncomputable def c4753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83ff30f8cfd0fc8cfe03c7cfcfff03f000c3c30f0f03f1
noncomputable def c4753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4753t⟩
theorem c4753t_closed : every (GhostNGram.checkLocal c4753M c4753S 1) c4753t.values = true := by
  decide +kernel
noncomputable def c4753 : VerifiedNonhalting4 := ⟨c4753M,
  GhostNGram.check_neverHalts c4753M c4753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4753t_closed)⟩
noncomputable def c4754M : Machine 4 := unpackMachine4 23077917597
noncomputable def c4754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f0ffcfff3c3c00c3c300fc0cfc
noncomputable def c4754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ff8cff0ffccfe33f43f230f83fe
noncomputable def c4754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4754tl c4754tr
noncomputable def c4754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4754t⟩
theorem c4754tl_closed : every (GhostNGram.checkLocal c4754M c4754S 1) c4754tl.values = true := by
  decide +kernel
theorem c4754tr_closed : every (GhostNGram.checkLocal c4754M c4754S 1) c4754tr.values = true := by
  decide +kernel
theorem c4754t_closed : every (GhostNGram.checkLocal c4754M c4754S 1) c4754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4754tl c4754tr (by decide +kernel) c4754tl_closed c4754tr_closed
noncomputable def c4754 : VerifiedNonhalting4 := ⟨c4754M,
  GhostNGram.check_neverHalts c4754M c4754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4754t_closed)⟩
noncomputable def c4755M : Machine 4 := unpackMachine4 23078077237
noncomputable def c4755tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b8900036a1000a000eeb400000032812d70000e571b5c000395c0001789ca06b89000040c016a01df110055800018000000000603124000018093560000602ada8077c44
noncomputable def c4755tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1de25eb8900778b76d5a3bc6af8b5c0ef17ca6d703bc5f2b126800058e000a3bc6a780000ef1382016b78bdb86adade2f6e1000a0001638b568ef1abe
noncomputable def c4755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3377589140397) c4755tl c4755tr
noncomputable def c4755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bc40018000), (unpackWindows 10 3 5 0x1b5c16b8ab6a02d6b8936ad2d5b89340028000), c4755t⟩
theorem c4755tl_closed : every (GhostNGram.checkLocal c4755M c4755S 2) c4755tl.values = true := by
  decide +kernel
theorem c4755tr_closed : every (GhostNGram.checkLocal c4755M c4755S 2) c4755tr.values = true := by
  decide +kernel
theorem c4755t_closed : every (GhostNGram.checkLocal c4755M c4755S 2) c4755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3377589140397) c4755tl c4755tr (by decide +kernel) c4755tl_closed c4755tr_closed
noncomputable def c4755 : VerifiedNonhalting4 := ⟨c4755M,
  GhostNGram.check_neverHalts c4755M c4755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4755t_closed)⟩
noncomputable def c4756M : Machine 4 := unpackMachine4 23078077277
noncomputable def c4756tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f8880076a1000a000eab400055e7281be2e01d70f000000032819e22001da86f88800040c016601d70f22d980001800000000060005580001809e22000103278b8075c3c
noncomputable def c4756tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9e2201d5edef8880757b72cf0000e35b17c00038d6000001d5e5c0028eaf99e2cf03abef18002800058ec4500000e080000eaf382c45a000267b17c0eafbc6
noncomputable def c4756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3373294172877) c4756tl c4756tr
noncomputable def c4756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3abc0018000), (unpackWindows 10 3 5 0x317c1678be2f3c5c059df119e2388b40028000), c4756t⟩
theorem c4756tl_closed : every (GhostNGram.checkLocal c4756M c4756S 2) c4756tl.values = true := by
  decide +kernel
theorem c4756tr_closed : every (GhostNGram.checkLocal c4756M c4756S 2) c4756tr.values = true := by
  decide +kernel
theorem c4756t_closed : every (GhostNGram.checkLocal c4756M c4756S 2) c4756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3373294172877) c4756tl c4756tr (by decide +kernel) c4756tl_closed c4756tr_closed
noncomputable def c4756 : VerifiedNonhalting4 := ⟨c4756M,
  GhostNGram.check_neverHalts c4756M c4756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4756t_closed)⟩
noncomputable def c4757M : Machine 4 := unpackMachine4 23078077297
noncomputable def c4757tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffd3c3c80ff10c3f433fd3cf30ffcc000c0f0303c33000f1
noncomputable def c4757tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffff3fffc0ff00fffc3ff0cff83ffe03fc8fff20c0fbc03f
noncomputable def c4757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c4757tl c4757tr
noncomputable def c4757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4757t⟩
theorem c4757tl_closed : every (GhostNGram.checkLocal c4757M c4757S 2) c4757tl.values = true := by
  decide +kernel
theorem c4757tr_closed : every (GhostNGram.checkLocal c4757M c4757S 2) c4757tr.values = true := by
  decide +kernel
theorem c4757t_closed : every (GhostNGram.checkLocal c4757M c4757S 2) c4757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c4757tl c4757tr (by decide +kernel) c4757tl_closed c4757tr_closed
noncomputable def c4757 : VerifiedNonhalting4 := ⟨c4757M,
  GhostNGram.check_neverHalts c4757M c4757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4757t_closed)⟩
noncomputable def c4758M : Machine 4 := unpackMachine4 23078077337
noncomputable def c4758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c4758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcf3e33f8ffe3ff43f203c43f133f4c3e
noncomputable def c4758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c4758tl c4758tr
noncomputable def c4758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4758t⟩
theorem c4758tl_closed : every (GhostNGram.checkLocal c4758M c4758S 1) c4758tl.values = true := by
  decide +kernel
theorem c4758tr_closed : every (GhostNGram.checkLocal c4758M c4758S 1) c4758tr.values = true := by
  decide +kernel
theorem c4758t_closed : every (GhostNGram.checkLocal c4758M c4758S 1) c4758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c4758tl c4758tr (by decide +kernel) c4758tl_closed c4758tr_closed
noncomputable def c4758 : VerifiedNonhalting4 := ⟨c4758M,
  GhostNGram.check_neverHalts c4758M c4758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4758t_closed)⟩
noncomputable def c4759M : Machine 4 := unpackMachine4 23078077357
noncomputable def c4759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c4759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfe3ff80ff0fc8c3e3cf4cfd3ff4f3e
noncomputable def c4759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c4759tl c4759tr
noncomputable def c4759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4759t⟩
theorem c4759tl_closed : every (GhostNGram.checkLocal c4759M c4759S 1) c4759tl.values = true := by
  decide +kernel
theorem c4759tr_closed : every (GhostNGram.checkLocal c4759M c4759S 1) c4759tr.values = true := by
  decide +kernel
theorem c4759t_closed : every (GhostNGram.checkLocal c4759M c4759S 1) c4759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c4759tl c4759tr (by decide +kernel) c4759tl_closed c4759tr_closed
noncomputable def c4759 : VerifiedNonhalting4 := ⟨c4759M,
  GhostNGram.check_neverHalts c4759M c4759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4759t_closed)⟩
noncomputable def c4760M : Machine 4 := unpackMachine4 23078077377
noncomputable def c4760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cccff33ff000c3c30f3c3c0c
noncomputable def c4760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff8c3e33f4ffd0fc8f3e
noncomputable def c4760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4760tl c4760tr
noncomputable def c4760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4760t⟩
theorem c4760tl_closed : every (GhostNGram.checkLocal c4760M c4760S 1) c4760tl.values = true := by
  decide +kernel
theorem c4760tr_closed : every (GhostNGram.checkLocal c4760M c4760S 1) c4760tr.values = true := by
  decide +kernel
theorem c4760t_closed : every (GhostNGram.checkLocal c4760M c4760S 1) c4760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4760tl c4760tr (by decide +kernel) c4760tl_closed c4760tr_closed
noncomputable def c4760 : VerifiedNonhalting4 := ⟨c4760M,
  GhostNGram.check_neverHalts c4760M c4760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4760t_closed)⟩
noncomputable def c4761M : Machine 4 := unpackMachine4 23078077397
noncomputable def c4761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc7ccc3c33f0cff33ff03033f3000c3c30f3c3c0c
noncomputable def c4761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc3ff3ff803f30fcf3e03f83f23ff40f230f8cfe
noncomputable def c4761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4761tl c4761tr
noncomputable def c4761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4761t⟩
theorem c4761tl_closed : every (GhostNGram.checkLocal c4761M c4761S 1) c4761tl.values = true := by
  decide +kernel
theorem c4761tr_closed : every (GhostNGram.checkLocal c4761M c4761S 1) c4761tr.values = true := by
  decide +kernel
theorem c4761t_closed : every (GhostNGram.checkLocal c4761M c4761S 1) c4761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4761tl c4761tr (by decide +kernel) c4761tl_closed c4761tr_closed
noncomputable def c4761 : VerifiedNonhalting4 := ⟨c4761M,
  GhostNGram.check_neverHalts c4761M c4761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4761t_closed)⟩
noncomputable def c4762M : Machine 4 := unpackMachine4 23078077437
noncomputable def c4762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c4762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fe0fc8c3e33f8ffe
noncomputable def c4762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4762tl c4762tr
noncomputable def c4762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4762t⟩
theorem c4762tl_closed : every (GhostNGram.checkLocal c4762M c4762S 1) c4762tl.values = true := by
  decide +kernel
theorem c4762tr_closed : every (GhostNGram.checkLocal c4762M c4762S 1) c4762tr.values = true := by
  decide +kernel
theorem c4762t_closed : every (GhostNGram.checkLocal c4762M c4762S 1) c4762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4762tl c4762tr (by decide +kernel) c4762tl_closed c4762tr_closed
noncomputable def c4762 : VerifiedNonhalting4 := ⟨c4762M,
  GhostNGram.check_neverHalts c4762M c4762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4762t_closed)⟩
noncomputable def c4763M : Machine 4 := unpackMachine4 23078077457
noncomputable def c4763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f43f1f0c40f1f0f7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c4763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3fe3ff8c3ef0c83f233fbffe
noncomputable def c4763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4763tl c4763tr
noncomputable def c4763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4763t⟩
theorem c4763tl_closed : every (GhostNGram.checkLocal c4763M c4763S 1) c4763tl.values = true := by
  decide +kernel
theorem c4763tr_closed : every (GhostNGram.checkLocal c4763M c4763S 1) c4763tr.values = true := by
  decide +kernel
theorem c4763t_closed : every (GhostNGram.checkLocal c4763M c4763S 1) c4763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4763tl c4763tr (by decide +kernel) c4763tl_closed c4763tr_closed
noncomputable def c4763 : VerifiedNonhalting4 := ⟨c4763M,
  GhostNGram.check_neverHalts c4763M c4763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4763t_closed)⟩
noncomputable def c4764M : Machine 4 := unpackMachine4 23078077477
noncomputable def c4764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c4764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfe0fc8c3ef0f83fe
noncomputable def c4764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4764tl c4764tr
noncomputable def c4764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4764t⟩
theorem c4764tl_closed : every (GhostNGram.checkLocal c4764M c4764S 1) c4764tl.values = true := by
  decide +kernel
theorem c4764tr_closed : every (GhostNGram.checkLocal c4764M c4764S 1) c4764tr.values = true := by
  decide +kernel
theorem c4764t_closed : every (GhostNGram.checkLocal c4764M c4764S 1) c4764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4764tl c4764tr (by decide +kernel) c4764tl_closed c4764tr_closed
noncomputable def c4764 : VerifiedNonhalting4 := ⟨c4764M,
  GhostNGram.check_neverHalts c4764M c4764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4764t_closed)⟩
noncomputable def c4765M : Machine 4 := unpackMachine4 23078077537
noncomputable def c4765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c00c3c300fc0cfc
noncomputable def c4765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff83f203c43f133f4c3e
noncomputable def c4765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4765tl c4765tr
noncomputable def c4765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4765t⟩
theorem c4765tl_closed : every (GhostNGram.checkLocal c4765M c4765S 1) c4765tl.values = true := by
  decide +kernel
theorem c4765tr_closed : every (GhostNGram.checkLocal c4765M c4765S 1) c4765tr.values = true := by
  decide +kernel
theorem c4765t_closed : every (GhostNGram.checkLocal c4765M c4765S 1) c4765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4765tl c4765tr (by decide +kernel) c4765tl_closed c4765tr_closed
noncomputable def c4765 : VerifiedNonhalting4 := ⟨c4765M,
  GhostNGram.check_neverHalts c4765M c4765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4765t_closed)⟩
noncomputable def c4766M : Machine 4 := unpackMachine4 23078077557
noncomputable def c4766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83ff30f8ffd0fc8cfe0fc7ffc03c7c3c00c3c30f3f0cfd
noncomputable def c4766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4766t⟩
theorem c4766t_closed : every (GhostNGram.checkLocal c4766M c4766S 1) c4766t.values = true := by
  decide +kernel
noncomputable def c4766 : VerifiedNonhalting4 := ⟨c4766M,
  GhostNGram.check_neverHalts c4766M c4766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4766t_closed)⟩
noncomputable def c4767M : Machine 4 := unpackMachine4 23078077577
noncomputable def c4767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0ffcc3e33f43f233fbffc03c7c3c00c3c30f3f03f1
noncomputable def c4767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4767t⟩
theorem c4767t_closed : every (GhostNGram.checkLocal c4767M c4767S 1) c4767t.values = true := by
  decide +kernel
noncomputable def c4767 : VerifiedNonhalting4 := ⟨c4767M,
  GhostNGram.check_neverHalts c4767M c4767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4767t_closed)⟩
noncomputable def c4768M : Machine 4 := unpackMachine4 23078077597
noncomputable def c4768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c4768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3fe0fc8c3e33f8ffe
noncomputable def c4768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4768tl c4768tr
noncomputable def c4768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4768t⟩
theorem c4768tl_closed : every (GhostNGram.checkLocal c4768M c4768S 1) c4768tl.values = true := by
  decide +kernel
theorem c4768tr_closed : every (GhostNGram.checkLocal c4768M c4768S 1) c4768tr.values = true := by
  decide +kernel
theorem c4768t_closed : every (GhostNGram.checkLocal c4768M c4768S 1) c4768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4768tl c4768tr (by decide +kernel) c4768tl_closed c4768tr_closed
noncomputable def c4768 : VerifiedNonhalting4 := ⟨c4768M,
  GhostNGram.check_neverHalts c4768M c4768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4768t_closed)⟩
noncomputable def c4769M : Machine 4 := unpackMachine4 23078237217
noncomputable def c4769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fc8c3e03c4030f0c0cfd
noncomputable def c4769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4769t⟩
theorem c4769t_closed : every (GhostNGram.checkLocal c4769M c4769S 1) c4769t.values = true := by
  decide +kernel
noncomputable def c4769 : VerifiedNonhalting4 := ⟨c4769M,
  GhostNGram.check_neverHalts c4769M c4769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4769t_closed)⟩
noncomputable def c4770M : Machine 4 := unpackMachine4 23206397217
noncomputable def c4770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f230f83c303f4cfd00c3c3003c43fd
noncomputable def c4770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4770t⟩
theorem c4770t_closed : every (GhostNGram.checkLocal c4770M c4770S 1) c4770t.values = true := by
  decide +kernel
noncomputable def c4770 : VerifiedNonhalting4 := ⟨c4770M,
  GhostNGram.check_neverHalts c4770M c4770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4770t_closed)⟩
noncomputable def c4771M : Machine 4 := unpackMachine4 23334397217
noncomputable def c4771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30f83c303fccfd00c3c3003c43f2
noncomputable def c4771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4771t⟩
theorem c4771t_closed : every (GhostNGram.checkLocal c4771M c4771S 1) c4771t.values = true := by
  decide +kernel
noncomputable def c4771 : VerifiedNonhalting4 := ⟨c4771M,
  GhostNGram.check_neverHalts c4771M c4771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4771t_closed)⟩
noncomputable def c4772M : Machine 4 := unpackMachine4 23462397217
noncomputable def c4772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3ff30f8ffd0fc8f3e03c7cf0ffc033000c3c30fcc0cfd
noncomputable def c4772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4772t⟩
theorem c4772t_closed : every (GhostNGram.checkLocal c4772M c4772S 1) c4772t.values = true := by
  decide +kernel
noncomputable def c4772 : VerifiedNonhalting4 := ⟨c4772M,
  GhostNGram.check_neverHalts c4772M c4772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4772t_closed)⟩
noncomputable def c4773M : Machine 4 := unpackMachine4 23526397217
noncomputable def c4773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30ffc3f23fc8c3e03c4cfd00c3c300cc4cf2
noncomputable def c4773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4773t⟩
theorem c4773t_closed : every (GhostNGram.checkLocal c4773M c4773S 1) c4773t.values = true := by
  decide +kernel
noncomputable def c4773 : VerifiedNonhalting4 := ⟨c4773M,
  GhostNGram.check_neverHalts c4773M c4773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4773t_closed)⟩
noncomputable def c4774M : Machine 4 := unpackMachine4 23590397217
noncomputable def c4774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff030c3c330f83320fc8f3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4774t⟩
theorem c4774t_closed : every (GhostNGram.checkLocal c4774M c4774S 1) c4774t.values = true := by
  decide +kernel
noncomputable def c4774 : VerifiedNonhalting4 := ⟨c4774M,
  GhostNGram.check_neverHalts c4774M c4774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4774t_closed)⟩
noncomputable def c4775M : Machine 4 := unpackMachine4 23654397217
noncomputable def c4775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0c0c3c33cf83f230f800333f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4775t⟩
theorem c4775t_closed : every (GhostNGram.checkLocal c4775M c4775S 1) c4775t.values = true := by
  decide +kernel
noncomputable def c4775 : VerifiedNonhalting4 := ⟨c4775M,
  GhostNGram.check_neverHalts c4775M c4775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4775t_closed)⟩
noncomputable def c4776M : Machine 4 := unpackMachine4 23846397217
noncomputable def c4776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fc8c3e0fcccfd00c3c3003c4ffd
noncomputable def c4776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4776t⟩
theorem c4776t_closed : every (GhostNGram.checkLocal c4776M c4776S 1) c4776t.values = true := by
  decide +kernel
noncomputable def c4776 : VerifiedNonhalting4 := ⟨c4776M,
  GhostNGram.check_neverHalts c4776M c4776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4776t_closed)⟩
noncomputable def c4777M : Machine 4 := unpackMachine4 24230397217
noncomputable def c4777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e0fcccfd00c3c3003c43f2
noncomputable def c4777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4777t⟩
theorem c4777t_closed : every (GhostNGram.checkLocal c4777M c4777S 1) c4777t.values = true := by
  decide +kernel
noncomputable def c4777 : VerifiedNonhalting4 := ⟨c4777M,
  GhostNGram.check_neverHalts c4777M c4777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4777t_closed)⟩
noncomputable def c4778M : Machine 4 := unpackMachine4 24294397217
noncomputable def c4778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e0fcccfd00c3c3003c43f2
noncomputable def c4778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4778t⟩
theorem c4778t_closed : every (GhostNGram.checkLocal c4778M c4778S 1) c4778t.values = true := by
  decide +kernel
noncomputable def c4778 : VerifiedNonhalting4 := ⟨c4778M,
  GhostNGram.check_neverHalts c4778M c4778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4778t_closed)⟩
noncomputable def c4779M : Machine 4 := unpackMachine4 24419357457
noncomputable def c4779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3ff4c3e0f0c0f130f40fc00c3c300ff0cfd
noncomputable def c4779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4779t⟩
theorem c4779t_closed : every (GhostNGram.checkLocal c4779M c4779S 1) c4779t.values = true := by
  decide +kernel
noncomputable def c4779 : VerifiedNonhalting4 := ⟨c4779M,
  GhostNGram.check_neverHalts c4779M c4779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4779t_closed)⟩
noncomputable def c4780M : Machine 4 := unpackMachine4 24547357457
noncomputable def c4780t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff00ffc303e00ff80fc3003c4f03d000c0f0300c3f030fd
noncomputable def c4780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c4780t⟩
theorem c4780t_closed : every (GhostNGram.checkLocal c4780M c4780S 2) c4780t.values = true := by
  decide +kernel
noncomputable def c4780 : VerifiedNonhalting4 := ⟨c4780M,
  GhostNGram.check_neverHalts c4780M c4780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4780t_closed)⟩
noncomputable def c4781M : Machine 4 := unpackMachine4 24547357497
noncomputable def c4781t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff00ffc03fe03f0cf03f003c430fd000c0f0300c3f0303e
noncomputable def c4781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c4781t⟩
theorem c4781t_closed : every (GhostNGram.checkLocal c4781M c4781S 2) c4781t.values = true := by
  decide +kernel
noncomputable def c4781 : VerifiedNonhalting4 := ⟨c4781M,
  GhostNGram.check_neverHalts c4781M c4781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4781t_closed)⟩
noncomputable def c4782M : Machine 4 := unpackMachine4 24739357217
noncomputable def c4782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30ffcc3e33f4ffd3cfbcf0ffc033000c3c30fcc00f1
noncomputable def c4782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4782t⟩
theorem c4782t_closed : every (GhostNGram.checkLocal c4782M c4782S 1) c4782t.values = true := by
  decide +kernel
noncomputable def c4782 : VerifiedNonhalting4 := ⟨c4782M,
  GhostNGram.check_neverHalts c4782M c4782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4782t_closed)⟩
noncomputable def c4783M : Machine 4 := unpackMachine4 24803677217
noncomputable def c4783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333dc3f40f1c0f433df3c3ff000c3c30fcc0331
noncomputable def c4783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc30ffc0c3330c3c33f08c3ecff4ffd3308f3e
noncomputable def c4783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4783tl c4783tr
noncomputable def c4783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4783t⟩
theorem c4783tl_closed : every (GhostNGram.checkLocal c4783M c4783S 1) c4783tl.values = true := by
  decide +kernel
theorem c4783tr_closed : every (GhostNGram.checkLocal c4783M c4783S 1) c4783tr.values = true := by
  decide +kernel
theorem c4783t_closed : every (GhostNGram.checkLocal c4783M c4783S 1) c4783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4783tl c4783tr (by decide +kernel) c4783tl_closed c4783tr_closed
noncomputable def c4783 : VerifiedNonhalting4 := ⟨c4783M,
  GhostNGram.check_neverHalts c4783M c4783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4783t_closed)⟩
noncomputable def c4784M : Machine 4 := unpackMachine4 24805277217
noncomputable def c4784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30f8cf23fc83c3f3f7c3d33f433100c3c3003c7ffd
noncomputable def c4784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4784t⟩
theorem c4784t_closed : every (GhostNGram.checkLocal c4784M c4784S 1) c4784t.values = true := by
  decide +kernel
noncomputable def c4784 : VerifiedNonhalting4 := ⟨c4784M,
  GhostNGram.check_neverHalts c4784M c4784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4784t_closed)⟩
noncomputable def c4785M : Machine 4 := unpackMachine4 24868317217
noncomputable def c4785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30ffcc3e3ff43023cfbff003c7f3000c3c30f3c0cfd
noncomputable def c4785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4785t⟩
theorem c4785t_closed : every (GhostNGram.checkLocal c4785M c4785S 1) c4785t.values = true := by
  decide +kernel
noncomputable def c4785 : VerifiedNonhalting4 := ⟨c4785M,
  GhostNGram.check_neverHalts c4785M c4785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4785t_closed)⟩
noncomputable def c4786M : Machine 4 := unpackMachine4 24870077217
noncomputable def c4786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30ffcc3e3ff43323cfbff003c7f3000c3c30f3c0cfd
noncomputable def c4786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4786t⟩
theorem c4786t_closed : every (GhostNGram.checkLocal c4786M c4786S 1) c4786t.values = true := by
  decide +kernel
noncomputable def c4786 : VerifiedNonhalting4 := ⟨c4786M,
  GhostNGram.check_neverHalts c4786M c4786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4786t_closed)⟩
noncomputable def c4787M : Machine 4 := unpackMachine4 24870237217
noncomputable def c4787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cf83c30fc833203c8c3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4787t⟩
theorem c4787t_closed : every (GhostNGram.checkLocal c4787M c4787S 1) c4787t.values = true := by
  decide +kernel
noncomputable def c4787 : VerifiedNonhalting4 := ⟨c4787M,
  GhostNGram.check_neverHalts c4787M c4787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4787t_closed)⟩
noncomputable def c4788M : Machine 4 := unpackMachine4 25059357457
noncomputable def c4788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcfffd30f8cff33f40f1f0f4cfc00c3c303ff3cfd
noncomputable def c4788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4788t⟩
theorem c4788t_closed : every (GhostNGram.checkLocal c4788M c4788S 1) c4788t.values = true := by
  decide +kernel
noncomputable def c4788 : VerifiedNonhalting4 := ⟨c4788M,
  GhostNGram.check_neverHalts c4788M c4788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4788t_closed)⟩
noncomputable def c4789M : Machine 4 := unpackMachine4 25187357257
noncomputable def c4789tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3fe0000123400000032816ce00001237ed9e6f9d5c01fe3ae75726d9e6f9d5c01ff9be75726d98eb9d5cfb66000e15007f8003854fb6600006000000000180015600006026d980001809b66000e153ed98eb9d5c
noncomputable def c4789tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3fda01d67d8003df37fe66cda01d67d80038075fbe6cda0002698ff680009a6000f5cdff98ffd5f37ee53ff55cdfb95b3d5f37ee53ff401d7b95b368003acd3fda000eb35b3d0075ee56cf55cdfb94002800058e
noncomputable def c4789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103661) c4789tll c4789tlr
noncomputable def c4789trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xfb677cdf2dc07fd737cb79b677cdf2de6d9d737cb7fb6601d72dc07f8075cb7fb675cdf2dc0005f37c9f000001d5e5c0005737c9f00003abce0cff6d7379f66cdb7cde7d8ff6df379f600019be4e0e6d98075cb7
noncomputable def c4789trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3e6f9bff01ff9bf5bac0038eb9bff9b679bf5bafed98ebd6eb01fe3af5bafed9e6fd6eb3fdb9be6f3cff68eb9bcf6cdb9be6f3c07f80096c39b660025b0fed980096c36cda3ae6f3e6d98ebd6eb
noncomputable def c4789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34325363895) c4789trl c4789trr
noncomputable def c4789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870147058166) c4789tl c4789tr
noncomputable def c4789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19be475cdf37ae6e01d40018000), (unpackWindows 8 3 5 0x1fff6ce6d99fed6cda001c0028000), c4789t⟩
theorem c4789tll_closed : every (GhostNGram.checkLocal c4789M c4789S 2) c4789tll.values = true := by
  decide +kernel
theorem c4789tlr_closed : every (GhostNGram.checkLocal c4789M c4789S 2) c4789tlr.values = true := by
  decide +kernel
theorem c4789tl_closed : every (GhostNGram.checkLocal c4789M c4789S 2) c4789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103661) c4789tll c4789tlr (by decide +kernel) c4789tll_closed c4789tlr_closed
theorem c4789trl_closed : every (GhostNGram.checkLocal c4789M c4789S 2) c4789trl.values = true := by
  decide +kernel
theorem c4789trr_closed : every (GhostNGram.checkLocal c4789M c4789S 2) c4789trr.values = true := by
  decide +kernel
theorem c4789tr_closed : every (GhostNGram.checkLocal c4789M c4789S 2) c4789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34325363895) c4789trl c4789trr (by decide +kernel) c4789trl_closed c4789trr_closed
theorem c4789t_closed : every (GhostNGram.checkLocal c4789M c4789S 2) c4789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870147058166) c4789tl c4789tr (by decide +kernel) c4789tl_closed c4789tr_closed
noncomputable def c4789 : VerifiedNonhalting4 := ⟨c4789M,
  GhostNGram.check_neverHalts c4789M c4789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4789t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
